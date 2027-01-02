package main

import (
	"bytes"
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"sort"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"time"
)

type rng struct {
	state uint64
}

func newRng(seed uint64) *rng {
	if seed == 0 {
		seed = 0x9e3779b97f4a7c15
	}
	return &rng{state: seed}
}

func (r *rng) next() uint64 {
	x := r.state
	x ^= x << 13
	x ^= x >> 7
	x ^= x << 17
	r.state = x
	return x
}

func (r *rng) below(n int) int {
	return int(r.next() % uint64(n))
}

func (r *rng) chance(num, den int) bool {
	return r.below(den) < num
}

type specCase struct {
	id       int
	name     string
	category string
	tla      string
	cfg      string
}

type outcome struct {
	exit      int
	distinct  int64
	generated int64
	depth     int64
	violProp  string
	traceLen  int
	raw       string
}

func shuffleNames(r *rng, groups [][]string) []string {
	var all []string
	switch r.below(3) {
	case 0:
		for _, g := range groups {
			all = append(all, g...)
		}
	case 1:
		// Interleave factors so TLC rank order mixes factors
		maxLen := 0
		for _, g := range groups {
			if len(g) > maxLen {
				maxLen = len(g)
			}
		}
		for i := 0; i < maxLen; i++ {
			for _, g := range groups {
				if i < len(g) {
					all = append(all, g[i])
				}
			}
		}
	default:
		for _, g := range groups {
			all = append(all, g...)
		}
		for i := len(all) - 1; i > 0; i-- {
			j := r.below(i + 1)
			all[i], all[j] = all[j], all[i]
		}
	}
	return all
}

func makeNames(prefix string, n int) []string {
	out := make([]string, n)
	for i := 0; i < n; i++ {
		out[i] = fmt.Sprintf("%s%d", prefix, i+1)
	}
	return out
}

func cfgConsts(names []string) string {
	parts := make([]string, len(names))
	for i, n := range names {
		parts[i] = fmt.Sprintf("%s = %s", n, n)
	}
	return "CONSTANTS " + strings.Join(parts, "\n          ") + "\n"
}

func genCase(id int) specCase {
	r := newRng(uint64(id)*0x9e3779b97f4a7c15 + 17)
	name := fmt.Sprintf("SymRand%03d", id)
	cat := id % 12

	// Group sizes small enough that both whole-group and factored run fast
	twoShapes := [][2]int{{2, 2}, {2, 3}, {3, 2}, {3, 3}, {4, 2}, {2, 4}}
	threeShapes := [][3]int{{2, 2, 2}, {3, 2, 2}, {2, 3, 2}}

	var body strings.Builder
	var extraCfg strings.Builder
	var consts []string
	var category string

	switch cat {
	case 0:
		// Separable BitSet over 2 or 3 disjoint factors
		category = "sep-bitset"
		var groups [][]string
		var setDefs, setNames, perms []string
		if r.chance(1, 2) {
			sh := twoShapes[r.below(len(twoShapes))]
			a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
			groups = [][]string{a, b}
			setDefs = []string{
				"A == {" + strings.Join(a, ", ") + "}",
				"B == {" + strings.Join(b, ", ") + "}",
			}
			setNames = []string{"A", "B"}
			perms = []string{"Permutations(A)", "Permutations(B)"}
		} else {
			sh := threeShapes[r.below(len(threeShapes))]
			a, b, c := makeNames("a", sh[0]), makeNames("b", sh[1]), makeNames("c", sh[2])
			groups = [][]string{a, b, c}
			setDefs = []string{
				"A == {" + strings.Join(a, ", ") + "}",
				"B == {" + strings.Join(b, ", ") + "}",
				"C == {" + strings.Join(c, ", ") + "}",
			}
			setNames = []string{"A", "B", "C"}
			perms = []string{"Permutations(A)", "Permutations(B)", "Permutations(C)"}
		}
		consts = shuffleNames(r, groups)
		lim := 2 + r.below(4)
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\n%s\nS == %s\nVARIABLE s\n",
			strings.Join(consts, ", "), strings.Join(setDefs, "\n"), strings.Join(setNames, " \\cup "))
		fmt.Fprintf(&body, "Init == s = {}\nNext == Cardinality(s) < %d /\\ \\E v \\in S \\ s : s' = s \\cup {v}\nPerms == %s\n",
			lim, strings.Join(perms, " \\cup "))

	case 1:
		// Multi-variable separate factors (Single(0), Single(1), optional Single(2))
		category = "sep-multivar"
		sh := threeShapes[r.below(len(threeShapes))]
		a, b, c := makeNames("a", sh[0]), makeNames("b", sh[1]), makeNames("c", sh[2])
		consts = shuffleNames(r, [][]string{a, b, c})
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nC == {%s}\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "), strings.Join(c, ", "))
		fmt.Fprintf(&body, "VARIABLES x, y, z\nInit == x = {} /\\ y = {} /\\ z = %s\n", c[r.below(len(c))])
		fmt.Fprintf(&body, "Next == \\/ \\E u \\in A \\ x : x' = x \\cup {u} /\\ UNCHANGED <<y, z>>\n")
		fmt.Fprintf(&body, "        \\/ \\E v \\in B \\ y : y' = y \\cup {v} /\\ UNCHANGED <<x, z>>\n")
		fmt.Fprintf(&body, "        \\/ \\E w \\in C : z' = w /\\ UNCHANGED <<x, y>>\n")
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B) \\cup Permutations(C)\n")

	case 2:
		// Separable sequence of cross-factor tuples <<a, b>> (lexicographic IOF!)
		category = "sep-seq-pairs"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		maxLen := 2
		fmt.Fprintf(&body, "EXTENDS Naturals, Sequences, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE q\nInit == q = <<>>\nNext == Len(q) < %d /\\ \\E u \\in A, v \\in B : q' = Append(q, <<u, v>>)\n", maxLen)
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 3:
		// Separable record with mixed factor fields & set of atoms
		category = "sep-record"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nS == A \\cup B\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE rec\nInit == rec = [p |-> %s, q |-> %s, seen |-> {}]\n", a[0], b[0])
		fmt.Fprintf(&body, "Next == Cardinality(rec.seen) < 3 /\\ \\E u \\in A, v \\in B : rec' = [p |-> u, q |-> v, seen |-> rec.seen \\cup {u, v}]\n")
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 4:
		// Separable function [A U B -> 0..k]
		category = "sep-fun-dom"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		maxVal := 1 + r.below(2)
		fmt.Fprintf(&body, "EXTENDS Naturals, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nS == A \\cup B\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE f\nInit == f = [v \\in S |-> 0]\nNext == \\E v \\in S : f[v] < %d /\\ f' = [f EXCEPT ![v] = @ + 1]\n", maxVal)
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 5:
		// Separable function [1..2 -> A U B] (fixed keys, multi-factor range)
		category = "sep-fun-fixed-key"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		fmt.Fprintf(&body, "EXTENDS Naturals, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nS == A \\cup B\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE f\nInit == f = [i \\in 1..2 |-> %s]\nNext == \\E i \\in 1..2, v \\in S : f' = [f EXCEPT ![i] = v]\n", a[0])
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 6:
		// Separable SparseSet of <<atom, int>> beside another factor
		category = "sep-sparse-set"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLES msgs, cur\nInit == msgs = {} /\\ cur = %s\n", b[0])
		fmt.Fprintf(&body, "Next == Cardinality(msgs) < 2 /\\ \\E u \\in A, v \\in B, k \\in {0, 5000} : msgs' = msgs \\cup {<<u, k>>} /\\ cur' = v\n")
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 7:
		// Coupled relation r \subseteq A \X B (whole-group fallback!)
		category = "coupled-rel"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		lim := 2 + r.below(2)
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nP == A \\X B\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE r\nInit == r = {}\nNext == Cardinality(r) < %d /\\ \\E p \\in P \\ r : r' = r \\cup {p}\n", lim)
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 8:
		// Coupled function f \in [A -> B] (whole-group fallback!)
		category = "coupled-fun"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		fmt.Fprintf(&body, "EXTENDS TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE f\nInit == f = [u \\in A |-> %s]\nNext == \\E u \\in A, v \\in B : f' = [f EXCEPT ![u] = v]\n", b[0])
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 9:
		// Coupled set of cross-factor sets {{a, b}} (whole-group fallback!)
		category = "coupled-set-of-sets"
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nPairs == {{u, v} : u \\in A, v \\in B}\n",
			strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
		fmt.Fprintf(&body, "VARIABLE r\nInit == r = {}\nNext == Cardinality(r) < 3 /\\ \\E p \\in Pairs \\ r : r' = r \\cup {p}\n")
		fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")

	case 10:
		// Overlapping sets or simultaneous cross-set generator (must NOT split!)
		if r.chance(1, 2) {
			category = "overlap-sets"
			n := 3 + r.below(2) // 3 or 4
			a := makeNames("a", n)
			consts = shuffleNames(r, [][]string{a})
			split := n - 1
			fmt.Fprintf(&body, "EXTENDS TLC\nCONSTANTS %s\nS == {%s}\n",
				strings.Join(consts, ", "), strings.Join(a, ", "))
			fmt.Fprintf(&body, "VARIABLE s\nInit == s = {}\nNext == \\E v \\in S \\ s : s' = s \\cup {v}\n")
			fmt.Fprintf(&body, "Perms == Permutations({%s}) \\cup Permutations({%s})\n",
				strings.Join(a[:split], ", "), strings.Join(a[split-1:], ", "))
		} else {
			category = "coupled-gen"
			a, b := makeNames("a", 2), makeNames("b", 2)
			consts = shuffleNames(r, [][]string{a, b})
			fmt.Fprintf(&body, "EXTENDS TLC\nCONSTANTS %s\nS == {%s}\n",
				strings.Join(consts, ", "), strings.Join(consts, ", "))
			fmt.Fprintf(&body, "Swap(x) == IF x = a1 THEN a2 ELSE IF x = a2 THEN a1 ELSE IF x = b1 THEN b2 ELSE b1\n")
			fmt.Fprintf(&body, "Gen == {[x \\in S |-> IF id THEN x ELSE Swap(x)] : id \\in BOOLEAN}\n")
			fmt.Fprintf(&body, "VARIABLE s\nInit == s = {}\nNext == \\E v \\in S \\ s : s' = s \\cup {v}\nPerms == Gen\n")
		}

	case 11:
		// Separable with asymmetric invariant or VIEW
		sh := twoShapes[r.below(4)]
		a, b := makeNames("a", sh[0]), makeNames("b", sh[1])
		consts = shuffleNames(r, [][]string{a, b})
		if r.chance(1, 2) {
			category = "sep-asym-inv"
			pickA, pickB := a[r.below(len(a))], b[r.below(len(b))]
			fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nS == A \\cup B\n",
				strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
			fmt.Fprintf(&body, "VARIABLE s\nInit == s = {}\nNext == Cardinality(s) < 3 /\\ \\E v \\in S \\ s : s' = s \\cup {v}\n")
			fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")
			if r.chance(1, 2) {
				fmt.Fprintf(&body, "Inv == ~(%s \\in s /\\ %s \\in s)\n", pickA, pickB)
			} else {
				fmt.Fprintf(&body, "Inv == (Cardinality(s \\cap A) = 1 => %s \\in s)\n", pickA)
			}
			extraCfg.WriteString("INVARIANT Inv\n")
		} else {
			category = "sep-view"
			fmt.Fprintf(&body, "EXTENDS Naturals, FiniteSets, TLC\nCONSTANTS %s\nA == {%s}\nB == {%s}\nS == A \\cup B\n",
				strings.Join(consts, ", "), strings.Join(a, ", "), strings.Join(b, ", "))
			fmt.Fprintf(&body, "VARIABLES s, step\nInit == s = {} /\\ step = 0\n")
			fmt.Fprintf(&body, "Next == step < 3 /\\ \\E v \\in S \\ s : s' = s \\cup {v} /\\ step' = step + 1\n")
			fmt.Fprintf(&body, "Perms == Permutations(A) \\cup Permutations(B)\n")
			fmt.Fprintf(&body, "V == s\n")
			extraCfg.WriteString("VIEW V\n")
		}
	}

	tla := fmt.Sprintf("---- MODULE %s ----\n%s====\n", name, body.String())
	cfg := cfgConsts(consts) + "INIT Init\nNEXT Next\nSYMMETRY Perms\nCHECK_DEADLOCK FALSE\n" + extraCfg.String()
	return specCase{
		id:       id,
		name:     name,
		category: category,
		tla:      tla,
		cfg:      cfg,
	}
}

var (
	reCounts = regexp.MustCompile(`(\d+) states generated, (\d+) distinct states found`)
	reDepth  = regexp.MustCompile(`The depth of the complete state graph search is (\d+)\.`)
	reViol   = regexp.MustCompile(`Error: Invariant (\S+) is violated\.`)
	reState  = regexp.MustCompile(`(?m)^State (\d+):`)
)

func runTLC(jar, workdir, tla, cfg string) (outcome, error) {
	metaDir := filepath.Join(workdir, "tlc-meta")
	defer os.RemoveAll(metaDir)
	cmd := exec.Command("java", "-XX:+UseParallelGC", "-Xmx512m", "-cp", jar,
		"tlc2.TLC", "-workers", "1", "-deadlock", "-metadir", metaDir, "-config", cfg, tla)
	var out bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &out
	err := cmd.Run()
	rc := 0
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			rc = ee.ExitCode()
		} else {
			return outcome{}, err
		}
	}
	text := out.String()
	res := outcome{exit: rc, raw: text}
	if m := reCounts.FindStringSubmatch(text); m != nil {
		res.generated, _ = strconv.ParseInt(m[1], 10, 64)
		res.distinct, _ = strconv.ParseInt(m[2], 10, 64)
	} else {
		return res, fmt.Errorf("TLC missing counts (exit %d): %s", rc, text)
	}
	if m := reDepth.FindStringSubmatch(text); m != nil {
		res.depth, _ = strconv.ParseInt(m[1], 10, 64)
	}
	if m := reViol.FindStringSubmatch(text); m != nil {
		res.violProp = m[1]
	}
	states := reState.FindAllStringSubmatch(text, -1)
	res.traceLen = len(states)
	return res, nil
}

type wsReport struct {
	Result string `json:"result"`
	Stats  *struct {
		Distinct  int64 `json:"distinct"`
		Generated int64 `json:"generated"`
		Depth     int64 `json:"depth"`
	} `json:"stats"`
	Violation *struct {
		Property string `json:"property"`
	} `json:"violation"`
	Trace []json.RawMessage `json:"trace"`
}

func runWarpspec(bin, backend, tla, cfg string) (outcome, error) {
	cmd := exec.Command(bin, "check", tla, cfg, "--cpu", "--cpu-backend", backend, "--no-cache", "--json")
	cmd.Env = append(os.Environ(), "CUDA_VISIBLE_DEVICES=", "WARPSPEC_NO_GPU=1")
	var stdout, stderr bytes.Buffer
	cmd.Stdout = &stdout
	cmd.Stderr = &stderr
	err := cmd.Run()
	rc := 0
	if err != nil {
		if ee, ok := err.(*exec.ExitError); ok {
			rc = ee.ExitCode()
		} else {
			return outcome{}, err
		}
	}
	var rep wsReport
	if jerr := json.Unmarshal(stdout.Bytes(), &rep); jerr != nil {
		return outcome{exit: rc, raw: stdout.String() + stderr.String()}, fmt.Errorf("bad json: %w (stdout=%s stderr=%s)", jerr, stdout.String(), stderr.String())
	}
	res := outcome{exit: rc, raw: stdout.String()}
	if rep.Stats != nil {
		res.distinct = rep.Stats.Distinct
		res.generated = rep.Stats.Generated
		res.depth = rep.Stats.Depth
	}
	if rep.Violation != nil {
		res.violProp = rep.Violation.Property
	}
	res.traceLen = len(rep.Trace)
	return res, nil
}

func matchOutcome(a, b outcome) bool {
	return a.exit == b.exit &&
		a.distinct == b.distinct &&
		a.generated == b.generated &&
		a.depth == b.depth &&
		a.violProp == b.violProp &&
		a.traceLen == b.traceLen
}

func main() {
	count := flag.Int("count", 320, "number of random models to compare")
	workers := flag.Int("workers", 8, "parallel workers")
	bin := flag.String("bin", "", "path to warpspec binary")
	jar := flag.String("jar", "tools/tla2tools.jar", "path to tla2tools.jar")
	flag.Parse()

	if *bin == "" {
		fmt.Fprintln(os.Stderr, "--bin is required")
		os.Exit(2)
	}
	start := time.Now()
	tmpRoot, err := os.MkdirTemp("", "warpspec-sym-diff-*")
	if err != nil {
		panic(err)
	}
	defer os.RemoveAll(tmpRoot)

	jobs := make(chan specCase, *count)
	for i := 1; i <= *count; i++ {
		jobs <- genCase(i)
	}
	close(jobs)

	var (
		mu       sync.Mutex
		catCount = map[string]int{}
		failures []string
		done     atomic.Int64
	)

	var wg sync.WaitGroup
	for w := 0; w < *workers; w++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for sc := range jobs {
				dir := filepath.Join(tmpRoot, sc.name)
				if err := os.MkdirAll(dir, 0o755); err != nil {
					panic(err)
				}
				tla := filepath.Join(dir, sc.name+".tla")
				cfg := filepath.Join(dir, sc.name+".cfg")
				_ = os.WriteFile(tla, []byte(sc.tla), 0o644)
				_ = os.WriteFile(cfg, []byte(sc.cfg), 0o644)

				tlc, errT := runTLC(*jar, dir, tla, cfg)
				jit, errJ := runWarpspec(*bin, "jit", tla, cfg)
				interp, errI := runWarpspec(*bin, "interp", tla, cfg)

				var fail string
				switch {
				case errT != nil:
					fail = fmt.Sprintf("%s (%s): TLC error: %v", sc.name, sc.category, errT)
				case errJ != nil:
					fail = fmt.Sprintf("%s (%s): jit error: %v", sc.name, sc.category, errJ)
				case errI != nil:
					fail = fmt.Sprintf("%s (%s): interp error: %v", sc.name, sc.category, errI)
				case !matchOutcome(tlc, jit):
					fail = fmt.Sprintf("%s (%s): jit mismatch!\n  TLC: %+v\n  JIT: %+v\n  TLA:\n%s", sc.name, sc.category, tlc, jit, sc.tla)
				case !matchOutcome(tlc, interp):
					fail = fmt.Sprintf("%s (%s): interp mismatch!\n  TLC:    %+v\n  INTERP: %+v\n  TLA:\n%s", sc.name, sc.category, tlc, interp, sc.tla)
				}

				mu.Lock()
				catCount[sc.category]++
				if fail != "" {
					failures = append(failures, fail)
				}
				mu.Unlock()
				n := done.Add(1)
				if n%50 == 0 || int(n) == *count {
					fmt.Printf("progress: %d/%d (%.1fs)\n", n, *count, time.Since(start).Seconds())
				}
				_ = os.RemoveAll(dir)
			}
		}()
	}
	wg.Wait()

	cats := make([]string, 0, len(catCount))
	for c := range catCount {
		cats = append(cats, c)
	}
	sort.Strings(cats)
	fmt.Printf("\nCompleted %d random models in %.1fs across %d categories:\n", *count, time.Since(start).Seconds(), len(cats))
	for _, c := range cats {
		fmt.Printf("  %-20s %d\n", c, catCount[c])
	}
	if len(failures) > 0 {
		fmt.Printf("\nFAILURES (%d):\n", len(failures))
		for i, f := range failures {
			if i >= 10 {
				fmt.Printf("... and %d more\n", len(failures)-10)
				break
			}
			fmt.Println(f)
		}
		os.Exit(1)
	}
	fmt.Println("\nALL RANDOM MODELS MATCHED TLC ON BOTH JIT AND INTERP (0 MISMATCHES)!")
}

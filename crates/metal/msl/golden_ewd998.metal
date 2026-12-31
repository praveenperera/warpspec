// Hand port of host/src/shared/ewd998.rs (the hand-compiled EWD998 of the CUDA spike) to the model
// interface bfs.metal expects, the golden reference for the Metal runtime: it shares no code
// with the Rust-to-MSL lowering. EWD_N is the node count, defined by the host

constant uint N = EWD_N;
constant int CMAX = 3;
constant uint PMAX = 3;
constant int QMAX = 9;

constant uint ACT = 0;
constant uint COL = 5;
constant uint CNT = 10;
constant uint PEN = 35;
constant uint POS = 50;
constant uint QB = 53;
constant uint TCOL = 60;
constant int C_OFF = 16;
constant int Q_OFF = 64;
constant int C_MIN = -16;
constant int Q_MIN = -64;

constant bool CHECK_DEADLOCK = false;
// the model prunes no state, so the kernels' sinks are never handed a pruned code to read
constant uint PRUNED_PROPERTY = 0u;
constant uint PRUNED_TRUNCATED = 0u;

inline bool active(ulong s, uint i) { return ((s >> (ACT + i)) & 1ul) != 0; }
inline bool black(ulong s, uint i) { return ((s >> (COL + i)) & 1ul) != 0; }
inline int counter(ulong s, uint i) { return int((s >> (CNT + 5 * i)) & 31ul) - C_OFF; }
inline uint pending(ulong s, uint i) { return uint((s >> (PEN + 3 * i)) & 7ul); }
inline uint token_pos(ulong s) { return uint((s >> POS) & 7ul); }
inline int token_q(ulong s) { return int((s >> QB) & 127ul) - Q_OFF; }
inline bool token_black(ulong s) { return ((s >> TCOL) & 1ul) != 0; }

inline ulong put(ulong s, uint off, uint width, ulong v) {
    ulong m = ((1ul << width) - 1ul) << off;
    return (s & ~m) | ((v << off) & m);
}
inline ulong with_bit(ulong s, uint off, bool b) { return put(s, off, 1, b ? 1ul : 0ul); }
inline ulong with_counter(ulong s, uint i, int c) { return put(s, CNT + 5 * i, 5, as_type<ulong>(long(c + C_OFF))); }
inline ulong with_pending(ulong s, uint i, uint p) { return put(s, PEN + 3 * i, 3, ulong(p)); }
inline ulong with_token(ulong s, uint pos, int q, bool b) {
    s = put(s, POS, 3, ulong(pos));
    s = put(s, QB, 7, as_type<ulong>(long(q + Q_OFF)));
    return with_bit(s, TCOL, b);
}

template <typename S>
uint successors(thread const State& st, thread S& sink) {
    ulong s = st[0];
    uint n = N;
    uint cnt = 0;
    uint pos = token_pos(s);
    int q = token_q(s);
    bool tb = token_black(s);

    // InitiateProbe: each true disjunct of the guard yields the successor once more, as TLC counts
    if (pos == 0) {
        State t;
        t[0] = with_token(with_bit(s, COL, false), n - 1, 0, false);
        uint hits = uint(tb) + uint(black(s, 0)) + uint(counter(s, 0) + q > 0);
        for (uint k = 0; k < hits; k++) {
            sink.generated();
            cnt++;
            sink.emit(t);
        }
    }

    // PassToken(i): only i = token.pos is enabled
    if (pos >= 1 && !active(s, pos)) {
        sink.generated();
        cnt++;
        int nq = q + counter(s, pos);
        bool nb = black(s, pos) || tb;
        if (nq <= QMAX) {
            if (nq < Q_MIN) {
                sink.overflow();
            } else {
                State t;
                t[0] = with_token(with_bit(s, COL + pos, false), pos - 1, nq, nb);
                sink.emit(t);
            }
        }
    }

    for (uint i = 0; i < n; i++) {
        int c = counter(s, i);
        bool act = active(s, i);
        if (act) {
            for (uint j = 0; j < n; j++) {
                if (j != i) {
                    sink.generated();
                    cnt++;
                    uint pj = pending(s, j) + 1;
                    if (c + 1 <= CMAX && pj <= PMAX) {
                        State t;
                        t[0] = with_pending(with_counter(s, i, c + 1), j, pj);
                        sink.emit(t);
                    }
                }
            }
        }

        uint pi = pending(s, i);
        if (pi > 0) {
            sink.generated();
            cnt++;
            if (c - 1 < C_MIN) {
                sink.overflow();
            } else {
                ulong t0 = with_pending(with_counter(s, i, c - 1), i, pi - 1);
                State t;
                t[0] = with_bit(with_bit(t0, COL + i, true), ACT + i, true);
                sink.emit(t);
            }
        }

        if (act) {
            sink.generated();
            cnt++;
            State t;
            t[0] = with_bit(s, ACT + i, false);
            sink.emit(t);
        }
    }
    return cnt;
}

/// TerminationDetection /\ Inv /\ TypeOK; 1 when any fails
uint invariants_hold(thread const State& st) {
    ulong s = st[0];
    uint n = N;
    uint pos = token_pos(s);
    int q = token_q(s);
    bool tb = token_black(s);
    int b = 0;
    int csum = 0;
    bool any_active = false;
    int tail = 0;
    bool tail_passive = true;
    int head = 0;
    bool head_black = false;
    for (uint i = 0; i < n; i++) {
        int c = counter(s, i);
        b += int(pending(s, i));
        csum += c;
        any_active = any_active || active(s, i);
        if (i > pos) {
            tail += c;
            tail_passive = tail_passive && !active(s, i);
        } else {
            head += c;
            head_black = head_black || black(s, i);
        }
    }
    bool type_ok = pos < n;
    bool detected = pos == 0 && !tb && q + counter(s, 0) == 0 && !black(s, 0) && !active(s, 0);
    bool termination = !any_active && b == 0;
    bool p0 = b == csum;
    bool p1 = tail_passive && (pos == n - 1 ? q == 0 : q == tail);
    bool p2 = head + q > 0;
    bool ok = type_ok && (!detected || termination) && p0 && (p1 || p2 || head_black || tb);
    return ok ? 0u : 1u;
}

/// splitmix64's finalizer, a bijection, so the fingerprint is exact
bool fingerprint(thread const State& st, thread ulong& key) {
    ulong x = 0x9e3779b97f4a7c15ul ^ st[0];
    x ^= x >> 30;
    x *= 0xbf58476d1ce4e5b9ul;
    x ^= x >> 27;
    x *= 0x94d049bb133111ebul;
    key = x ^ (x >> 31);
    return true;
}

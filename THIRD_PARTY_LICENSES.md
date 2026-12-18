# Third-party licenses

This repository is licensed under Apache-2.0 (see `LICENSE`). It also contains, embeds or links the third-party material below, which keeps its own license.

The release archives and npm packages hold the `warpspec` binary together with `LICENSE` and this file. The binary embeds the TLA+ module sources and the SANY port described under [Built into the binary](#built-into-the-binaries), and statically links the Rust crates listed under [Rust crates linked into the binary](#rust-crates-linked-into-the-binaries). The copyright notices and license texts that cover them are reproduced in full in this file.

## Included in this repository

### tlaplus/Examples specifications (MIT)

Files under `specs/` were copied from [tlaplus/Examples](https://github.com/tlaplus/Examples) at commit `ca16805`. The `results/examples-*.tsv` files are derived from that repository's `manifest.json` files. None of them are built into the binaries.

- Unmodified copies: `specs/ewd998/{EWD998,AsyncTerminationDetection}.tla`, `specs/ewd998-tlamc/AsyncTerminationDetection.tla`, `specs/lamport_mutex/{LamportMutex.tla,MCLamportMutex.tla,MCLamportMutex.cfg}`, `specs/paxos_commit/{PaxosCommit.tla,PaxosCommit.cfg,TCommit.tla}`, `specs/kvs/{KeyValueStore.tla,MCKVS.tla,MCKVSSafety{Small,Medium,Large}.cfg}`, and everything under `specs/sym/`.
- Modified: `specs/ewd998-tlamc/EWD998.tla` (its `Sum` is rewritten as a recursive fold).
- The other configs and modules in `specs/` (`*_safety.cfg`, `MC_c*.cfg`, `MC_n4_c*.cfg`, `MC_EWD998_big*`, `MC_EWD998_p5_N4.cfg`, `PaxosCommit_{a4,rm3}.cfg`, `MCKVSSafetyMediumNoSym.cfg`) and `specs/regress/` are original to this repository.

```
MIT License

Copyright (c) 2016: The TLA+ project and other contributors:
https://github.com/tlaplus/Examples/graphs/contributors

Permission is hereby granted, free of charge, to any person obtaining
a copy of this software and associated documentation files (the
"Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to
permit persons to whom the Software is furnished to do so, subject to
the following conditions:

The above copyright notice and this permission notice shall be
included in all copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND,
EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE
LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION
OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION
WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
```

### Committed PTX (Apache-2.0)

`crates/kernels/ptx/tla_gpu.sm_120.ptx` is compiler output built from `crates/kernels/` together with the `cuda-device` crate of [NVIDIA/cuda-rust](https://github.com/NVIDIA/cuda-rust) at `8d82548`, which is licensed under Apache-2.0 (full text under [Apache License 2.0](#apache-license-20)). It is not built into the binaries.

## Built into the binaries

### TLA+ modules and the SANY port (MIT, BSD-2-Clause)

The `warpspec-modules` crate (`crates/modules/lib.rs`) compiles these module sources into the generator and into `warpspec`, which resolves them for `warpspec sany`, so specs that extend them need no `--lib`. Their licenses and copyright notices are in [`crates/modules/NOTICE.md`](crates/modules/NOTICE.md), [`crates/modules/CommunityModules/LICENSE`](crates/modules/CommunityModules/LICENSE) and [`crates/modules/tlapm/LICENSE`](crates/modules/tlapm/LICENSE), and are reproduced in full below.

- `crates/modules/Bags.tla` is the standard module from the [TLA+ tools](https://github.com/tlaplus/tlaplus), with `EXTENDS TLC` added, as vendored by tla-mc 0.2.2.
- `crates/modules/tla2tools/{TLCExt,Randomization}.tla` are unmodified copies of the standard modules in `tla2tools.jar` v1.8.0 (rev `40a7882`) from the TLA+ tools.
- `crates/modules/CommunityModules/*.tla` are unmodified copies of the non-theorem modules of [CommunityModules](https://github.com/tlaplus/CommunityModules), and of its theorem modules `SequencesExtTheorems` and `FunctionTheorems`, at commit `cbf7a66`, MIT licensed, Copyright (c) 2019 TLA+.
- `crates/modules/tlapm/*.tla` are unmodified copies of the proof modules `TLAPS`, `NaturalsInduction`, `WellFoundedInduction`, `FiniteSetTheorems` and `SequenceTheorems` from the `library/` directory of [tlapm](https://github.com/tlaplus/tlapm) at commit `8759f9c`, BSD-2-Clause licensed, Copyright (c) 2008 INRIA and Microsoft Corporation, Copyright (c) 2023 Linux Foundation.

`crates/syntax/` (the `warpspec-syntax` crate) ports SANY's grammar (`javacc/tla+.jj`) and operator tables from the [TLA+ tools](https://github.com/tlaplus/tlaplus) (rev `40a7882`) to Rust in `crates/syntax/src/lexer.rs`, `crates/syntax/src/ops.rs` and `crates/syntax/src/parser/`, and `crates/syntax/stdlib/*.tla` are unmodified copies of the standard modules in `tla2tools.jar` v1.8.0 (rev `40a7882`), which the crate embeds (`crates/syntax/src/sema/load.rs`). The license and copyright notices are in [`crates/syntax/NOTICE.md`](crates/syntax/NOTICE.md), and are reproduced in full below.

Which binary carries what:

| Material | `warpspec` |
| --- | --- |
| SANY port (`crates/syntax/src`) and `crates/syntax/stdlib/*.tla` | Embedded |
| `crates/modules/Bags.tla` | Embedded (for `warpspec sany`, the built-in generator, and the runtime sources) |
| `crates/modules/tla2tools/*.tla` | Embedded (for `warpspec sany` and the built-in generator) |
| `crates/modules/CommunityModules/*.tla` | Embedded (for `warpspec sany` and the built-in generator) |
| `crates/modules/tlapm/*.tla` | Embedded (for `warpspec sany` and the built-in generator) |

#### TLA+ tools (MIT)

Covers the SANY port in `syntax/src`, `syntax/stdlib/*.tla`, `gen/modules/Bags.tla` and `gen/modules/tla2tools/{TLCExt,Randomization}.tla`. Embedded in `warpspec`.

```
MIT License

Copyright (c) 199? HP Corporation
Copyright (c) 2003 Microsoft Corporation
Copyright (c) 2023 Linux Foundation

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

#### CommunityModules (MIT)

Covers `gen/modules/CommunityModules/*.tla`. Embedded in `warpspec`.

```
MIT License

Copyright (c) 2019 TLA+

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

#### tlapm library modules (BSD-2-Clause)

Covers `gen/modules/tlapm/*.tla`. Embedded in `warpspec`.

```
Copyright (c) 2008 INRIA and Microsoft Corporation
Copyright (c) 2023 Linux Foundation

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are
met:

  * Redistributions of source code must retain the above copyright
    notice, this list of conditions and the following disclaimer.

  * Redistributions in binary form must reproduce the above copyright
    notice, this list of conditions and the following disclaimer in
    the documentation and/or other materials provided with the
    distribution.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS
"AS IS" AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT
LIMITED TO, THE IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR
A PARTICULAR PURPOSE ARE DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT
OWNER OR CONTRIBUTORS BE LIABLE FOR ANY DIRECT, INDIRECT, INCIDENTAL,
SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES (INCLUDING, BUT NOT
LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES; LOSS OF USE,
DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON ANY
THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

## Rust standard library

Both binaries statically link the Rust standard library (`core`, `alloc`, `std` and their bundled components) of the stable toolchain that built them.

- The standard library: `Apache-2.0 OR MIT`, Copyright The Rust Project Developers (see https://thanks.rust-lang.org). These binaries use it under MIT.
- Its Unicode data tables (`library/core/src/unicode`): Unicode-3.0, Copyright © 1991-2024 Unicode, Inc. The license text is under [Unicode License v3](#unicode-license-v3).
- `compiler-builtins`, which includes code derived from LLVM's compiler-rt: `Apache-2.0 WITH LLVM-exception AND (Apache-2.0 OR MIT)`, Copyright 2003-2019 University of Illinois at Urbana-Champaign and The Rust Project Developers.

The toolchain's `share/doc/rust/COPYRIGHT-library.html` lists every component of the standard library with its license and copyright. All of them are covered by the license texts in this file.

## Rust crates linked into the binaries

`warpspec` statically links the crates.io crates below. The list is the normal (non-dev, non-build) dependency closure of the package in the workspace `Cargo.lock`, over the five release targets (Linux x86_64 and arm64, macOS x86_64 and arm64, Windows x86_64), leaving out the repository's own crates and procedural-macro crates, which run only at compile time. The Targets column names the release targets that link a crate. A crate's copyright notice is quoted from its license files, or, where those carry none, its authors are taken from its `Cargo.toml`.

License expressions found: `MIT OR Apache-2.0` (written `Apache-2.0 OR MIT`, `MIT/Apache-2.0` or `Apache-2.0 / MIT` by some crates), `MIT`, `Apache-2.0 WITH LLVM-exception`, `Zlib OR Apache-2.0 OR MIT`, `MIT OR Zlib OR Apache-2.0`, `BSD-2-Clause OR MIT OR Apache-2.0`, `0BSD OR MIT OR Apache-2.0`, `Unlicense OR MIT`, `ISC`, `Zlib`, `BSD-3-Clause` and `(MIT OR Apache-2.0) AND Unicode-3.0`.

Every crate that offers a choice of licenses offers MIT among them, and these binaries use each such crate under MIT. The licenses that apply are therefore MIT, Apache-2.0 with the LLVM exception, ISC, Zlib, BSD-3-Clause (for the zstd crates and the Zstandard library) and Unicode-3.0 (for `unicode-ident`, together with MIT); their full texts follow the table. The Cranelift, regalloc2, target-lexicon and Wasmtime crates are licensed under Apache-2.0 with the LLVM exception.

| Crate | Version | License | Targets | Copyright notice |
| --- | --- | --- | --- | --- |
| [`addr2line`](https://crates.io/crates/addr2line/0.27.1) | 0.27.1 | `Apache-2.0 OR MIT` | Linux, macOS | Copyright (c) 2016-2018 The gimli Developers |
| [`adler2`](https://crates.io/crates/adler2/2.0.1) | 2.0.1 | `0BSD OR MIT OR Apache-2.0` | Linux, macOS | Copyright (C) Jonas Schievink <jonasschievink@gmail.com> |
| [`allocator-api2`](https://crates.io/crates/allocator-api2/0.2.22) | 0.2.22 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Zakarum |
| [`anstream`](https://crates.io/crates/anstream/1.0.0) | 1.0.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`anstyle`](https://crates.io/crates/anstyle/1.0.14) | 1.0.14 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`anstyle-parse`](https://crates.io/crates/anstyle-parse/1.0.0) | 1.0.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`anstyle-query`](https://crates.io/crates/anstyle-query/1.1.5) | 1.1.5 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`anstyle-wincon`](https://crates.io/crates/anstyle-wincon/3.0.11) | 3.0.11 | `MIT OR Apache-2.0` | Windows | Copyright (c) Individual contributors |
| [`arbitrary`](https://crates.io/crates/arbitrary/1.5.0) | 1.5.0 | `MIT OR Apache-2.0` | All | Copyright (c) 2019 Manish Goregaokar |
| [`backtrace`](https://crates.io/crates/backtrace/0.3.77) | 0.3.77 | `MIT OR Apache-2.0` | All | Copyright (c) 2014 Alex Crichton |
| [`bitflags`](https://crates.io/crates/bitflags/2.13.2) | 2.13.2 | `MIT OR Apache-2.0` | macOS | Copyright (c) 2014 The Rust Project Developers |
| [`block-buffer`](https://crates.io/crates/block-buffer/0.10.4) | 0.10.4 | `MIT OR Apache-2.0` | All | Copyright (c) 2018-2019 The RustCrypto Project Developers |
| [`bumpalo`](https://crates.io/crates/bumpalo/3.20.4) | 3.20.4 | `MIT OR Apache-2.0` | All | Copyright (c) 2019 Nick Fitzgerald |
| [`cfg-if`](https://crates.io/crates/cfg-if/1.0.5) | 1.0.5 | `MIT OR Apache-2.0` | All | Copyright (c) 2014 Alex Crichton |
| [`clap`](https://crates.io/crates/clap/4.6.7) | 4.6.7 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`clap_builder`](https://crates.io/crates/clap_builder/4.6.7) | 4.6.7 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`clap_lex`](https://crates.io/crates/clap_lex/1.1.1) | 1.1.1 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`color-eyre`](https://crates.io/crates/color-eyre/0.6.5) | 0.6.5 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Jane Lusby |
| [`color-spantrace`](https://crates.io/crates/color-spantrace/0.3.0) | 0.3.0 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Jane Lusby |
| [`colorchoice`](https://crates.io/crates/colorchoice/1.0.5) | 1.0.5 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`cpufeatures`](https://crates.io/crates/cpufeatures/0.2.17) | 0.2.17 | `MIT OR Apache-2.0` | All | Copyright (c) 2020-2025 The RustCrypto Project Developers |
| [`cranelift-assembler-x64`](https://crates.io/crates/cranelift-assembler-x64/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line or authors in the crate; see its repository |
| [`cranelift-bforest`](https://crates.io/crates/cranelift-bforest/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-bitset`](https://crates.io/crates/cranelift-bitset/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-codegen`](https://crates.io/crates/cranelift-codegen/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-codegen-shared`](https://crates.io/crates/cranelift-codegen-shared/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-control`](https://crates.io/crates/cranelift-control/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-entity`](https://crates.io/crates/cranelift-entity/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-frontend`](https://crates.io/crates/cranelift-frontend/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`cranelift-native`](https://crates.io/crates/cranelift-native/0.138.0) | 0.138.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Cranelift Project Developers |
| [`crypto-common`](https://crates.io/crates/crypto-common/0.1.7) | 0.1.7 | `MIT OR Apache-2.0` | All | Copyright (c) 2021 RustCrypto Developers |
| [`digest`](https://crates.io/crates/digest/0.10.7) | 0.10.7 | `MIT OR Apache-2.0` | All | Copyright (c) 2017 Artyom Pavlov |
| [`dispatch2`](https://crates.io/crates/dispatch2/0.3.1) | 0.3.1 | `Zlib OR Apache-2.0 OR MIT` | macOS | No copyright line in the crate; authors: Mads Marquart, Mary |
| [`equivalent`](https://crates.io/crates/equivalent/1.0.3) | 1.0.3 | `Apache-2.0 OR MIT` | All | Copyright (c) 2016--2023 |
| [`eyre`](https://crates.io/crates/eyre/0.6.14) | 0.6.14 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: David Tolnay, Jane Lusby |
| [`fnv`](https://crates.io/crates/fnv/1.0.7) | 1.0.7 | `Apache-2.0 / MIT` | All | Copyright (c) 2017 Contributors |
| [`foldhash`](https://crates.io/crates/foldhash/0.2.0) | 0.2.0 | `Zlib` | All | Copyright (c) 2024 Orson Peters |
| [`generic-array`](https://crates.io/crates/generic-array/0.14.7) | 0.14.7 | `MIT` | All | Copyright (c) 2015 Bartłomiej Kamiński |
| [`gimli`](https://crates.io/crates/gimli/0.33.0) | 0.33.0 | `MIT OR Apache-2.0` | All | Copyright (c) 2015 The Rust Project Developers |
| [`gimli`](https://crates.io/crates/gimli/0.34.0) | 0.34.0 | `MIT OR Apache-2.0` | Linux, macOS | Copyright (c) 2015 The Rust Project Developers |
| [`hashbrown`](https://crates.io/crates/hashbrown/0.16.1) | 0.16.1 | `MIT OR Apache-2.0` | All | Copyright (c) 2016 Amanieu d'Antras |
| [`hashbrown`](https://crates.io/crates/hashbrown/0.17.2) | 0.17.2 | `MIT OR Apache-2.0` | All | Copyright (c) 2016 Amanieu d'Antras |
| [`indenter`](https://crates.io/crates/indenter/0.3.4) | 0.3.4 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Jane Lusby |
| [`indexmap`](https://crates.io/crates/indexmap/2.14.2) | 2.14.2 | `Apache-2.0 OR MIT` | All | Copyright (c) 2016--2017 |
| [`is_terminal_polyfill`](https://crates.io/crates/is_terminal_polyfill/1.70.2) | 1.70.2 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`itoa`](https://crates.io/crates/itoa/1.0.19) | 1.0.19 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: David Tolnay |
| [`lazy_static`](https://crates.io/crates/lazy_static/1.5.1) | 1.5.1 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Marvin Löbel |
| [`libc`](https://crates.io/crates/libc/0.2.191) | 0.2.191 | `MIT OR Apache-2.0` | All | Copyright (c) The Rust Project Developers |
| [`libloading`](https://crates.io/crates/libloading/0.9.0) | 0.9.0 | `ISC` | All | Copyright © 2015, Simonas Kazlauskas |
| [`libm`](https://crates.io/crates/libm/0.2.16) | 0.2.16 | `MIT` | All | Copyright (c) 2018 Jorge Aparicio, with portions from musl libc and CORE-MATH (see the libm notice below) |
| [`log`](https://crates.io/crates/log/0.4.35) | 0.4.35 | `MIT OR Apache-2.0` | All | Copyright (c) 2014 The Rust Project Developers |
| [`mach2`](https://crates.io/crates/mach2/0.6.0) | 0.6.0 | `BSD-2-Clause OR MIT OR Apache-2.0` | macOS arm64 | Copyright (c) 2019 Nick Fitzgerald, 2021 Yuki Okushi |
| [`memchr`](https://crates.io/crates/memchr/2.8.3) | 2.8.3 | `Unlicense OR MIT` | All | Copyright (c) 2015 Andrew Gallant |
| [`memmap2`](https://crates.io/crates/memmap2/0.9.12) | 0.9.12 | `MIT OR Apache-2.0` | All | Copyright (c) 2020 Yevhenii Reizner<br>Copyright (c) 2015 Dan Burkert |
| [`miniz_oxide`](https://crates.io/crates/miniz_oxide/0.9.1) | 0.9.1 | `MIT OR Zlib OR Apache-2.0` | Linux, macOS | Copyright 2013-2014 RAD Game Tools and Valve Software<br>Copyright 2010-2014 Rich Geldreich and Tenacious Software LLC<br>Copyright (c) 2017 Frommi<br>Copyright (c) 2017-2024 oyvindln<br>Copyright (c) 2020 Frommi |
| [`objc2`](https://crates.io/crates/objc2/0.6.5) | 0.6.5 | `MIT` | macOS | No copyright line in the crate; authors: Mads Marquart |
| [`objc2-core-foundation`](https://crates.io/crates/objc2-core-foundation/0.3.2) | 0.3.2 | `Zlib OR Apache-2.0 OR MIT` | macOS | No copyright line or authors in the crate; see its repository |
| [`objc2-encode`](https://crates.io/crates/objc2-encode/4.1.0) | 4.1.0 | `MIT` | macOS | No copyright line in the crate; authors: Mads Marquart |
| [`objc2-foundation`](https://crates.io/crates/objc2-foundation/0.3.2) | 0.3.2 | `MIT` | macOS | No copyright line or authors in the crate; see its repository |
| [`objc2-metal`](https://crates.io/crates/objc2-metal/0.3.2) | 0.3.2 | `Zlib OR Apache-2.0 OR MIT` | macOS | No copyright line or authors in the crate; see its repository |
| [`object`](https://crates.io/crates/object/0.40.0) | 0.40.0 | `Apache-2.0 OR MIT` | Linux, macOS | Copyright (c) 2015 The Gimli Developers |
| [`once_cell`](https://crates.io/crates/once_cell/1.21.4) | 1.21.4 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Aleksey Kladov |
| [`once_cell_polyfill`](https://crates.io/crates/once_cell_polyfill/1.70.2) | 1.70.2 | `MIT OR Apache-2.0` | Windows | Copyright (c) Individual contributors |
| [`owo-colors`](https://crates.io/crates/owo-colors/4.4.0) | 4.4.0 | `MIT` | All | Copyright (c) 2020 - present The owo-colors Developers |
| [`pin-project-lite`](https://crates.io/crates/pin-project-lite/0.2.17) | 0.2.17 | `Apache-2.0 OR MIT` | All | No copyright line or authors in the crate; see its repository |
| [`proc-macro2`](https://crates.io/crates/proc-macro2/1.0.107) | 1.0.107 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: David Tolnay, Alex Crichton |
| [`quote`](https://crates.io/crates/quote/1.0.47) | 1.0.47 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: David Tolnay |
| [`regalloc2`](https://crates.io/crates/regalloc2/0.15.3) | 0.15.3 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: Chris Fallin, Mozilla SpiderMonkey Developers |
| [`rustc-demangle`](https://crates.io/crates/rustc-demangle/0.1.28) | 0.1.28 | `MIT/Apache-2.0` | All | Copyright (c) 2014 Alex Crichton |
| [`rustc-hash`](https://crates.io/crates/rustc-hash/2.1.3) | 2.1.3 | `Apache-2.0 OR MIT` | All | No copyright line in the crate; authors: The Rust Project Developers |
| [`serde`](https://crates.io/crates/serde/1.0.229) | 1.0.229 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Erick Tryzelaar, David Tolnay |
| [`serde_core`](https://crates.io/crates/serde_core/1.0.229) | 1.0.229 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: Erick Tryzelaar, David Tolnay |
| [`serde_json`](https://crates.io/crates/serde_json/1.0.154) | 1.0.154 | `MIT OR Apache-2.0` | All | No copyright line or authors in the crate; see its repository |
| [`serde_spanned`](https://crates.io/crates/serde_spanned/1.1.3) | 1.1.3 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`sha2`](https://crates.io/crates/sha2/0.10.9) | 0.10.9 | `MIT OR Apache-2.0` | All | Copyright (c) 2006-2009 Graydon Hoare<br>Copyright (c) 2009-2013 Mozilla Foundation<br>Copyright (c) 2016 Artyom Pavlov |
| [`sharded-slab`](https://crates.io/crates/sharded-slab/0.1.7) | 0.1.7 | `MIT` | All | Copyright (c) 2019 Eliza Weisman |
| [`smallvec`](https://crates.io/crates/smallvec/1.16.6) | 1.16.6 | `MIT OR Apache-2.0` | All | Copyright (c) 2018 The Servo Project Developers |
| [`stable_deref_trait`](https://crates.io/crates/stable_deref_trait/1.2.1) | 1.2.1 | `MIT OR Apache-2.0` | All | Copyright (c) 2017 Robert Grosse |
| [`strsim`](https://crates.io/crates/strsim/0.11.1) | 0.11.1 | `MIT` | All | Copyright (c) 2015 Danny Guo<br>Copyright (c) 2016 Titus Wormer <tituswormer@gmail.com><br>Copyright (c) 2018 Akash Kurdekar |
| [`syn`](https://crates.io/crates/syn/2.0.119) | 2.0.119 | `MIT OR Apache-2.0` | All | No copyright line in the crate; authors: David Tolnay |
| [`target-lexicon`](https://crates.io/crates/target-lexicon/0.13.6) | 0.13.6 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: Dan Gohman |
| [`thread_local`](https://crates.io/crates/thread_local/1.1.10) | 1.1.10 | `MIT OR Apache-2.0` | All | Copyright (c) 2016 The Rust Project Developers |
| [`toml`](https://crates.io/crates/toml/1.2.3+spec-1.1.0) | 1.2.3+spec-1.1.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`toml_datetime`](https://crates.io/crates/toml_datetime/1.1.3+spec-1.1.0) | 1.1.3+spec-1.1.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`toml_parser`](https://crates.io/crates/toml_parser/1.1.7+spec-1.1.0) | 1.1.7+spec-1.1.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`toml_writer`](https://crates.io/crates/toml_writer/1.2.0+spec-1.1.0) | 1.2.0+spec-1.1.0 | `MIT OR Apache-2.0` | All | Copyright (c) Individual contributors |
| [`tracing`](https://crates.io/crates/tracing/0.1.44) | 0.1.44 | `MIT` | All | Copyright (c) 2019 Tokio Contributors |
| [`tracing-core`](https://crates.io/crates/tracing-core/0.1.36) | 0.1.36 | `MIT` | All | Copyright (c) 2019 Tokio Contributors |
| [`tracing-error`](https://crates.io/crates/tracing-error/0.2.1) | 0.2.1 | `MIT` | All | Copyright (c) 2019 Tokio Contributors |
| [`tracing-subscriber`](https://crates.io/crates/tracing-subscriber/0.3.23) | 0.3.23 | `MIT` | All | Copyright (c) 2019 Tokio Contributors |
| [`typenum`](https://crates.io/crates/typenum/1.20.1) | 1.20.1 | `MIT OR Apache-2.0` | All | Copyright (c) 2014 Paho Lurie-Gregg |
| [`unicode-ident`](https://crates.io/crates/unicode-ident/1.0.27) | 1.0.27 | `(MIT OR Apache-2.0) AND Unicode-3.0` | All | Copyright © 1991-2023 Unicode, Inc. |
| [`utf8parse`](https://crates.io/crates/utf8parse/0.2.2) | 0.2.2 | `Apache-2.0 OR MIT` | All | Copyright (c) 2016 Joe Wilm |
| [`wasmtime-internal-core`](https://crates.io/crates/wasmtime-internal-core/51.0.0) | 51.0.0 | `Apache-2.0 WITH LLVM-exception` | All | No copyright line in the crate; authors: The Wasmtime Project Developers |
| [`windows-link`](https://crates.io/crates/windows-link/0.2.1) | 0.2.1 | `MIT OR Apache-2.0` | Windows | Copyright (c) Microsoft Corporation. |
| [`windows-sys`](https://crates.io/crates/windows-sys/0.61.2) | 0.61.2 | `MIT OR Apache-2.0` | Windows | Copyright (c) Microsoft Corporation. |
| [`winnow`](https://crates.io/crates/winnow/1.0.5) | 1.0.5 | `MIT` | All | No copyright line or authors in the crate; see its repository |
| [`zmij`](https://crates.io/crates/zmij/1.0.23) | 1.0.23 | `MIT` | All | No copyright line in the crate; authors: David Tolnay |
| [`zstd`](https://crates.io/crates/zstd/0.14.0) | 0.14.0 | `BSD-3-Clause` | All | Copyright (c) 2026, Alexandre Bury |
| [`zstd-safe`](https://crates.io/crates/zstd-safe/8.0.0) | 8.0.0 | `BSD-3-Clause` | All | Copyright (c) 2026, Alexandre Bury |
| [`zstd-sys`](https://crates.io/crates/zstd-sys/2.1.2+zstd.1.5.7) | 2.1.2+zstd.1.5.7 | `BSD-3-Clause` | All | Copyright (c) 2026, Alexandre Bury; the Zstandard library 1.5.7 (libzstd), whose C sources it compiles into the binaries: Copyright (c) Meta Platforms, Inc. and affiliates |

### MIT License

Applies to each crate above licensed under, or used here under, MIT, with that crate's copyright notice from the table in place of the copyright line.

```
MIT License

Copyright (c) <year> <copyright holders>

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
```

### libm notice

The `libm` crate's license file adds this notice to its MIT license:

```
This Rust library contains the following copyrights:

    Copyright (c) 2018 Jorge Aparicio

Portions of this software are derived from third-party works licensed under
terms compatible with the above MIT license:

* musl libc https://www.musl-libc.org/. This library contains the following
  copyright:

      Copyright © 2005-2020 Rich Felker, et al.

* The CORE-MATH project https://core-math.gitlabpages.inria.fr/. CORE-MATH
  routines are available under the MIT license on a per-file basis.

The musl libc COPYRIGHT file also includes the following notice relevant to
math portions of the library:

------------------------------------------------------------------------------
Much of the math library code (src/math/* and src/complex/*) is
Copyright © 1993,2004 Sun Microsystems or
Copyright © 2003-2011 David Schultz or
Copyright © 2003-2009 Steven G. Kargl or
Copyright © 2003-2009 Bruce D. Evans or
Copyright © 2008 Stephen L. Moshier or
Copyright © 2017-2018 Arm Limited
and labelled as such in comments in the individual source files. All
have been licensed under extremely permissive terms.
------------------------------------------------------------------------------

Copyright notices are retained in src/* files where relevant.
```

### Apache License 2.0

Applies, with the LLVM exception that follows, to the crates licensed under `Apache-2.0 WITH LLVM-exception`. Also covers the `cuda-device` crate the committed PTX was built with.

```
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.
```

### LLVM exception

```
--- LLVM Exceptions to the Apache 2.0 License ----

As an exception, if, as a result of your compiling your source code, portions
of this Software are embedded into an Object form of such source code, you
may redistribute such embedded portions in such Object form without complying
with the conditions of Sections 4(a), 4(b) and 4(d) of the License.

In addition, if you combine or link compiled forms of this Software with
software that is licensed under the GPLv2 ("Combined Software") and if a
court of competent jurisdiction determines that the patent provision (Section
3), the indemnity provision (Section 9) or other Section of the License
conflicts with the conditions of the GPLv2, you may retroactively and
prospectively choose to deem waived or otherwise exclude such Section(s) of
the License, but only in their entirety and only with respect to the Combined
Software.
```

### ISC License

Applies to `libloading`.

```
Copyright © 2015, Simonas Kazlauskas

Permission to use, copy, modify, and/or distribute this software for any purpose with or without
fee is hereby granted, provided that the above copyright notice and this permission notice appear
in all copies.

THE SOFTWARE IS PROVIDED "AS IS" AND THE AUTHOR DISCLAIMS ALL WARRANTIES WITH REGARD TO THIS
SOFTWARE INCLUDING ALL IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS. IN NO EVENT SHALL THE
AUTHOR BE LIABLE FOR ANY SPECIAL, DIRECT, INDIRECT, OR CONSEQUENTIAL DAMAGES OR ANY DAMAGES
WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS, WHETHER IN AN ACTION OF CONTRACT,
NEGLIGENCE OR OTHER TORTIOUS ACTION, ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF
THIS SOFTWARE.
```

### BSD 3-Clause License

Applies to `zstd`, `zstd-safe` and `zstd-sys`, and to the Zstandard library (libzstd 1.5.7), whose C sources `zstd-sys` compiles into the binaries. The Zstandard library is offered under BSD-3-Clause or GPL-2.0-only; these binaries use it under BSD-3-Clause.

The `zstd`, `zstd-safe` and `zstd-sys` crates:

```
BSD 3-Clause License

Copyright (c) 2026, Alexandre Bury

Redistribution and use in source and binary forms, with or without
modification, are permitted provided that the following conditions are met:

1. Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

2. Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

3. Neither the name of the copyright holder nor the names of its
   contributors may be used to endorse or promote products derived from
   this software without specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS"
AND ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE
IMPLIED WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE
FOR ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL
DAMAGES (INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR
SERVICES; LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER
CAUSED AND ON ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY,
OR TORT (INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE
OF THIS SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

The Zstandard library:

```
BSD License

For Zstandard software

Copyright (c) Meta Platforms, Inc. and affiliates. All rights reserved.

Redistribution and use in source and binary forms, with or without modification,
are permitted provided that the following conditions are met:

 * Redistributions of source code must retain the above copyright notice, this
   list of conditions and the following disclaimer.

 * Redistributions in binary form must reproduce the above copyright notice,
   this list of conditions and the following disclaimer in the documentation
   and/or other materials provided with the distribution.

 * Neither the name Facebook, nor Meta, nor the names of its contributors may
   be used to endorse or promote products derived from this software without
   specific prior written permission.

THIS SOFTWARE IS PROVIDED BY THE COPYRIGHT HOLDERS AND CONTRIBUTORS "AS IS" AND
ANY EXPRESS OR IMPLIED WARRANTIES, INCLUDING, BUT NOT LIMITED TO, THE IMPLIED
WARRANTIES OF MERCHANTABILITY AND FITNESS FOR A PARTICULAR PURPOSE ARE
DISCLAIMED. IN NO EVENT SHALL THE COPYRIGHT HOLDER OR CONTRIBUTORS BE LIABLE FOR
ANY DIRECT, INDIRECT, INCIDENTAL, SPECIAL, EXEMPLARY, OR CONSEQUENTIAL DAMAGES
(INCLUDING, BUT NOT LIMITED TO, PROCUREMENT OF SUBSTITUTE GOODS OR SERVICES;
LOSS OF USE, DATA, OR PROFITS; OR BUSINESS INTERRUPTION) HOWEVER CAUSED AND ON
ANY THEORY OF LIABILITY, WHETHER IN CONTRACT, STRICT LIABILITY, OR TORT
(INCLUDING NEGLIGENCE OR OTHERWISE) ARISING IN ANY WAY OUT OF THE USE OF THIS
SOFTWARE, EVEN IF ADVISED OF THE POSSIBILITY OF SUCH DAMAGE.
```

### zlib License

Applies to `foldhash`.

```
Copyright (c) 2024 Orson Peters

This software is provided 'as-is', without any express or implied warranty. In
no event will the authors be held liable for any damages arising from the use of
this software.

Permission is granted to anyone to use this software for any purpose, including
commercial applications, and to alter it and redistribute it freely, subject to
the following restrictions:

1. The origin of this software must not be misrepresented; you must not claim
    that you wrote the original software. If you use this software in a product,
    an acknowledgment in the product documentation would be appreciated but is
    not required.

2. Altered source versions must be plainly marked as such, and must not be
    misrepresented as being the original software.

3. This notice may not be removed or altered from any source distribution.
```

### Unicode License v3

Applies to `unicode-ident`, together with MIT (Copyright © 1991-2023 Unicode, Inc., as below), and to the Rust standard library's Unicode tables (Copyright © 1991-2024 Unicode, Inc.).

```
UNICODE LICENSE V3

COPYRIGHT AND PERMISSION NOTICE

Copyright © 1991-2023 Unicode, Inc.

NOTICE TO USER: Carefully read the following legal agreement. BY
DOWNLOADING, INSTALLING, COPYING OR OTHERWISE USING DATA FILES, AND/OR
SOFTWARE, YOU UNEQUIVOCALLY ACCEPT, AND AGREE TO BE BOUND BY, ALL OF THE
TERMS AND CONDITIONS OF THIS AGREEMENT. IF YOU DO NOT AGREE, DO NOT
DOWNLOAD, INSTALL, COPY, DISTRIBUTE OR USE THE DATA FILES OR SOFTWARE.

Permission is hereby granted, free of charge, to any person obtaining a
copy of data files and any associated documentation (the "Data Files") or
software and any associated documentation (the "Software") to deal in the
Data Files or Software without restriction, including without limitation
the rights to use, copy, modify, merge, publish, distribute, and/or sell
copies of the Data Files or Software, and to permit persons to whom the
Data Files or Software are furnished to do so, provided that either (a)
this copyright and permission notice appear with all copies of the Data
Files or Software, or (b) this copyright and permission notice appear in
associated Documentation.

THE DATA FILES AND SOFTWARE ARE PROVIDED "AS IS", WITHOUT WARRANTY OF ANY
KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF
MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT OF
THIRD PARTY RIGHTS.

IN NO EVENT SHALL THE COPYRIGHT HOLDER OR HOLDERS INCLUDED IN THIS NOTICE
BE LIABLE FOR ANY CLAIM, OR ANY SPECIAL INDIRECT OR CONSEQUENTIAL DAMAGES,
OR ANY DAMAGES WHATSOEVER RESULTING FROM LOSS OF USE, DATA OR PROFITS,
WHETHER IN AN ACTION OF CONTRACT, NEGLIGENCE OR OTHER TORTIOUS ACTION,
ARISING OUT OF OR IN CONNECTION WITH THE USE OR PERFORMANCE OF THE DATA
FILES OR SOFTWARE.

Except as contained in this notice, the name of a copyright holder shall
not be used in advertising or otherwise to promote the sale, use or other
dealings in these Data Files or Software without prior written
authorization of the copyright holder.
```

## Fetched when `warpspec check` builds a runner (not included)

`warpspec check` builds `host/`, and `kernels/` for GPU runs, from source on the user's machine, where Cargo downloads their dependencies. The binaries do not include them.

- [NVIDIA/cuda-rust](https://github.com/NVIDIA/cuda-rust) (Apache-2.0), a git dependency of `kernels/`.
- The crates.io dependencies of `host/` and `kernels/`, such as `cudarc` (MIT OR Apache-2.0).

## Tools used only for oracle runs (not included)

The scripts that produce reference counts expect these in the gitignored `tools/` and `third_party/` directories: `tla2tools.jar` v1.8.0 from [tlaplus/tlaplus](https://github.com/tlaplus/tlaplus) (MIT), [CommunityModules](https://github.com/tlaplus/CommunityModules) (MIT), and the [tlapm](https://github.com/tlaplus/tlapm) `library/` modules.

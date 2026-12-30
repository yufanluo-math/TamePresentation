# Source provenance

Yufan Luo's [article](https://hexagonmath.org/2612.11387v1) and [supplement](https://yufanluo-math.github.io/files/tame-presentation/) are the source of this distribution. The article modules, standalone statements and paper checks are kept in `Harbater/`, `Statement/` and `ExtraReplay/`. This Lake project takes the source modules needed by the article and its checks. The upstream download scripts, compiled objects and historical logs are unnecessary for the source build and are omitted.

## Arithmetic

The [licence for the included OpenAI sources](licenses/OpenAI.txt) is Apache-2.0. The original copyright notices are retained.

| Source | Revision | Modules included |
| --- | --- | ---: |
| OpenAI Math, foundational inputs | [25d68c0](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI) | 4,487 |
| OpenAI Math, BSD inputs | [0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI) | 3,634 |
| OpenAI Math, additional arithmetic | [0364b3e](https://github.com/openai/math/tree/0364b3e06d1c3b91010358658966a9ae79491f15/lean/OAI) | 77 |

The [module table](provenance/ports.tsv) records three SHA-256 digests per file, for the upstream source, the Lean 4.36.0 port from the supplement, and the file included here. The 623 adapted modules carry a change notice. Changes include module headers, imports and compatibility edits. For detailed correspondence with the arithmetic results in Appendix A, see [the declaration table](provenance/appendix.tsv). Its links and line numbers refer to the upstream revision.

## Finite groups and ramification

* [AxiomMath/CFSGCorollary](https://github.com/AxiomMath/CFSGCorollary/tree/22c642fc61d6a010107d71559357365cfc4459cf) supplies the `CFSGCorollary` modules and `Comparator/Solution.lean`. The latter appears at [TameGroups/Pair.lean](TameGroups/Pair.lean). See [Apache-2.0](licenses/CFSGCorollary.txt).
* [AxiomMath/LeanEval-solutions](https://github.com/AxiomMath/LeanEval-solutions/blob/88fe48fb09ede5083add0877f1b2247f68c7a5dd/cfsg/LeanEval/Schreier/Main.lean) supplies [TameGroups/SchreierProof.lean](TameGroups/SchreierProof.lean). See [Apache-2.0](licenses/Schreier.txt).
* [FiniteSimple.lean](FiniteSimple.lean) uses these module names and imports the [certified classification](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356) through the source-compatible fork described below. This project does not distribute precompiled classification objects.
* [TauCeti](https://github.com/TauCetiProject/TauCeti/tree/d91980bdc255e6e50506be147ad9bcb88eb9fcc0) supplies both the classification interface and the lemmas on the different. Its modules replace the seven overlapping local files in the original supplement. The calls in [Tame/Different.lean](Tame/Different.lean) and [Tame/RamifiedProduct.lean](Tame/RamifiedProduct.lean) follow this revision's ideal and maximality arguments.
* [Mathlib](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842) supplies the background definitions in the challenge. All external Git revisions are recorded in [lake-manifest.json](lake-manifest.json). Each dependency remains under its own licence.

## Certificate data paths

The [dependency revision](https://github.com/yufanluo-math/CFSG/tree/81c69180d55b9d40852d25c04400198543106a06) is based on [AxiomMath/CFSG](https://github.com/AxiomMath/CFSG/tree/b78a4e29973b8eaa19bd9f951f597338d80ff356) under [Apache-2.0](https://github.com/yufanluo-math/CFSG/blob/81c69180d55b9d40852d25c04400198543106a06/LICENSE). The upstream .a suffix for finite-group tables conflicts with the archive suffix checked by Palomar. Thirteen data files now use .certdata. Eleven Lean files update only the paths and add a change notice. The [verification log](https://github.com/yufanluo-math/CFSG/actions/runs/52668674728) records identical Git objects for the 1,696,312 bytes of certificate data. All size checks, numerical checks and proofs are unchanged.

Nine certificate readers now use the CFSG package root determined by the calling Lean module. The fork exposes the existing `CFSG.KC.Repo.pkgRoot` helper for this purpose. This allows Lake to build CFSG from a parent project without copying data into that project. The [Lean 4.36.0 regression test](https://github.com/yufanluo-math/CFSG/actions/runs/52725491593) compiles the affected readers and `Certificates.Kernel.Sporadic.Fi22.F3152Bind` from a separate Lake project.

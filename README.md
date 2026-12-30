# Finite presentation of tame Galois groups with restricted ramification

**Yufan Luo** · [Hexagon 2612.11387v1](https://hexagonmath.org/2612.11387v1) · [Original electronic supplement](https://yufanluo-math.github.io/files/tame-presentation/)

## Build

Install [elan](https://lean-lang.org/install/) and Git. Unzip the source archive or clone this repository. In the directory containing `lakefile.toml` run

```sh
lake build
```

The project pins Lean **4.36.0** and all 11 Git dependencies. The first build needs network access to Lean releases and GitHub. Keep the committed `lake-manifest.json`. The ported arithmetic sources are already in the tree. No preliminary source-generation step is needed.

For a clean checkout on Linux the full sequence is

```sh
git clone https://github.com/yufanluo-math/TamePresentation.git
cd TamePresentation
lake build
```

**Resources.** Use a short path, a case-sensitive filesystem and a machine with ample memory and disk. The proof uses the classification of finite simple groups. A cold build of that dependency can exceed the resources available on a laptop or a hosted CI runner. To limit concurrency try `LEAN_NUM_THREADS=2 lake build`. To fill the matching Mathlib cache explicitly, run `lake exe cache get` before the build. That cache covers only part of this development.

**Verification status.** The original supplement reports checks under its own build procedure. This distribution changes how dependencies are built. At packaging time a clean full build on the pinned toolchain and the official comparison were pending. Check the [workflow runs](https://github.com/yufanluo-math/TamePresentation/actions) for the exact revision you use. Checking statements alone does not verify the proofs.

## What is checked

For a number field K, take the maximal Galois extension unramified outside a finite set S and at most tamely ramified at the finite primes of S. Give its Galois group the Krull topology. Write x for the natural logarithm of the product of distinct rational primes below the finite support. The empty product is one.

| Article | Declaration in `TameSolution` | Proof in the article development |
| --- | --- | --- |
| Theorem A | `TameSubmission.theorem_A` | [`Harbater.Article.theorem_A`](Harbater/AllPrimes.lean) |
| Corollary 1.2 | `TameSubmission.corollary` | [`Harbater.Article.conjecture_2_1`](Harbater/Corollary.lean) |
| Theorem B | `TameSubmission.theorem_B` | [`Harbater.Article.theorem_B`](Harbater/AllPrimesB.lean) |

* **Theorem A.** The least number d of topological generators satisfies d ≤ Cₖ (1 + x/log(2+x)) for a constant depending only on K. The Lean statement also supplies a sequence with x tending to infinity along which d ≥ (1−ε)x/log x eventually for every ε > 0. The nonnegative constant can be enlarged to a positive one.
* **Harbater's conjecture.** For every positive squarefree N, take the places of the rationals above the prime divisors of N and infinity. Every finite continuous quotient needs at most log N + C generators, with one absolute constant C. This includes N = 1.
* **Theorem B.** The profinite group is finitely presented. Let r be the least relation count among presentations with d generators. The integer r − d lies between zero and the number of archimedean places. Subtract one from that upper bound if K has a real place or at least two distinct rational primes lie below the finite support. The Lean declaration uses K in `Type`.

In A and B only finite places affect the extension and x. [ExtraReplay/Paper.lean](ExtraReplay/Paper.lean) gives the convention that S contains all archimedean places. [Statement/Claim.lean](Statement/Claim.lean) defines the statements using Mathlib alone. [Statement/Proof.lean](Statement/Proof.lean) connects them to the paper. The default target covers all 174 article modules, their dependencies, the paper checks and [TamePresentation.lean](TamePresentation.lean). It fails if any of the three submitted results uses an axiom set different from `propext`, `Classical.choice` and `Quot.sound`.

## Independent comparison

[Comparator](comparator.json) compares [TameChallenge.lean](TameChallenge.lean) and [TameSolution.lean](TameSolution.lean) in separate environments. The challenge imports only Mathlib. Its three intentional `by sorry` bodies mark the statements to compare. The solution uses the proofs in `Statement.Proof`. The default proof target excludes the challenge. Do not import both modules into one file.

```sh
lake build TameChallenge
lake comparator
```

The first command checks only the statements and produces three expected warnings. Run the second in a supported Linux sandbox. The [Palomar workflow](.github/workflows/palomar.yml) requests the official full mechanical preflight for the selected commit. Registration and editorial review are separate steps.

For an optional offline check of the file inventory, local imports and source digests, run `python3 scripts/check_sources.py` with Python 3.11 or later.

## Attribution and review

The [source record](https://hexagonmath.org/2612.11387v1) describes the author's mathematical contributions, the use of ChatGPT and Codex, and human review focused on Sections 1–3. Codex also assisted with this port. [formalization.yaml](formalization.yaml) records the mathematical sources, scope, automation and limitations. [THIRD-PARTY.md](THIRD-PARTY.md) identifies upstream formalizations, revisions and compatibility changes.

Original contributions © 2026 Yufan Luo, [CC BY-SA 4.0](LICENSE). Third-party sources retain their respective licences.

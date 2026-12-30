# Radicals of Ideals in Lean 4

Machine-checked proofs of the basic properties of the radical of an ideal, written in [Lean 4](https://lean-lang.org) with [Mathlib](https://github.com/leanprover-community/mathlib4). This is Exercise 1.13 in Atiyah and Macdonald's *Introduction to Commutative Algebra*.

Let `R` be a commutative ring with 1. The radical of an ideal `I`, written `r(I)`, is the set of all `x` in `R` with `xⁿ ∈ I` for some `n`.

## What is proved

| Part | Statement | Lean name |
|---|---|---|
| (i) | `I ⊆ r(I)` | `le_radical` |
| (ii) | `r(r(I)) = r(I)` | `radical_radical` |
| (iii) | `r(IJ) = r(I ∩ J)` | `radical_mul_eq_radical_inf` |
| (iii) | `r(I ∩ J) = r(I) ∩ r(J)` | `radical_inf` |
| (iv) | `r(I) = (1)` if and only if `I = (1)` | `radical_eq_top_iff` |
| helper | If `I ⊆ J`, then `r(I) ⊆ r(J)` | `radical_mono` |
| (v) | `r(I + J) = r(r(I) + r(J))` | `radical_add` |
| (vi) | If `P` is prime, then `r(Pⁿ) = P` for all `n > 0` | `radical_prime_pow` |

The proofs are in [`Radicals/Basic.lean`](Radicals/Basic.lean).

## Notes on the proofs

- Most parts work directly with elements: take `x` with some power in one ideal, and find a power of `x` in the other.
- In (iii), if `xⁿ` is in both `I` and `J`, then `x²ⁿ = xⁿ · xⁿ` is in `IJ`. The second equality uses the first.
- Part (v) uses containments instead of elements. This avoids expanding powers of a sum `a + b`.

## What comes from Mathlib

Rings, ideals, prime ideals and the definition of the radical are Mathlib's, along with basic lemmas about them. Mathlib already has versions of these results. I proved them separately for practice, and my proofs don't use Mathlib's versions.

## Building it

[Install Lean](https://lean-lang.org/install/), then run:

```
git clone https://github.com/bakau2024/Radicals.git
cd Radicals
lake exe cache get
lake build
```

If the build finishes without errors or `sorry` warnings, Lean has checked every proof.

## Background

This is my second Lean project, after a proof of the [first isomorphism theorem](https://github.com/bakau2024/FirstIso).

I am still getting used to using Lean, in fact, I wanted to prove these because I had already proven them by hand for one of my algebra classes. I thought, since I knew the proofs, the Lean part would come easy. However, I am noticing that the hardest parts about writing in Lean is recognizing whats in the library that I can use (finding what lemmas I can apply at certain times). I am hoping that, as I use Lean more and more, I can get more familiar with the library. Next, I'd like to try some basic results about subgroups.

Claude, an AI assistant, set up the theorem statements, pointed me to Mathlib lemmas, gave hints and worked through some of the steps with me, and helped write this README.
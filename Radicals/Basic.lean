import Mathlib.RingTheory.Ideal.Operations

set_option linter.style.header false

/-!
# Radicals of ideals

Atiyah–Macdonald, *Introduction to Commutative Algebra*, Exercise 1.13.

Throughout, `R` is a commutative ring with 1, and `I`, `J`, `P` are ideals of `R`.
The radical of `I`, written `r(I)` in the book, is `I.radical` here.
-/

namespace Radicals

variable {R : Type*} [CommRing R] (I J P : Ideal R)

/-- (i) `I ⊆ r(I)` -/
theorem le_radical : I ≤ I.radical := by
  intro x hx
  use 1
  rw[pow_one]
  exact hx

/-- (ii) `r(r(I)) = r(I)` -/
theorem radical_radical : I.radical.radical = I.radical := by
  apply le_antisymm
  · intro x hx
    rw[Ideal.mem_radical_iff] at hx
    obtain⟨ n,hn ⟩ := hx
    obtain⟨ y,hy ⟩ := hn
    rw[← pow_mul] at hy
    use n * y
  · intro h hx
    use 1
    rw[pow_one]
    exact hx

/-- (iii), first equality: `r(IJ) = r(I ∩ J)` -/
theorem radical_mul_eq_radical_inf : (I * J).radical = (I ⊓ J).radical := by
  apply le_antisymm
  · intro x hx
    rw[Ideal.mem_radical_iff] at hx
    obtain ⟨ n, hn ⟩ := hx
    have h2 : x^n ∈ I ⊓ J := Ideal.mul_le_inf hn
    use n
  · intro x hx
    rw[Ideal.mem_radical_iff] at hx
    obtain ⟨ n, hn ⟩ := hx
    have h2 : x^n ∈ I := hn.1
    have h3 : x^n ∈ J := hn.2
    use 2 * n
    rw [two_mul, pow_add]
    exact Ideal.mul_mem_mul h2 h3

/-- (iii), second equality: `r(I ∩ J) = r(I) ∩ r(J)` -/
theorem radical_inf : (I ⊓ J).radical = I.radical ⊓ J.radical := by
  apply le_antisymm
  · intro x hx
    obtain ⟨ n, hn ⟩ := hx
    have h2 : x^n ∈ I := hn.1
    have h3 : x^n ∈ J := hn.2
    constructor
    · use n
    · use n
  · intro x hx
    obtain ⟨hI, hJ⟩ := hx
    obtain ⟨ n, hn ⟩ := hI
    obtain ⟨ m, hm ⟩ := hJ
    rw[← radical_mul_eq_radical_inf I J]
    use n + m
    rw[pow_add]
    exact Ideal.mul_mem_mul hn hm

/-- (iv) `r(I) = (1)` if and only if `I = (1)` -/
theorem radical_eq_top_iff : I.radical = ⊤ ↔ I = ⊤ := by
  constructor
  · intro h
    rw [Ideal.eq_top_iff_one] at h
    rw [Ideal.eq_top_iff_one]
    obtain ⟨n, hn⟩ := h
    rw[one_pow] at hn
    exact hn
  · intro h
    rw [Ideal.eq_top_iff_one] at h
    rw [Ideal.eq_top_iff_one]
    use 1
    rw[one_pow]
    exact h

/-- Helper theorem: If `I ⊆ J`, then `r(I) ⊆ r(J)` -/
theorem radical_mono (h : I ≤ J) : I.radical ≤ J.radical := by
  intro x hx
  obtain ⟨ n, hn ⟩ := hx
  use n
  exact h hn

/-- (v) `r(I + J) = r(r(I) + r(J))` -/
theorem radical_add : (I + J).radical = (I.radical + J.radical).radical := by
  have key : I + J ≤ I.radical + J.radical := by
    apply sup_le
    · exact le_trans (le_radical I) le_sup_left
    · exact le_trans (le_radical J) le_sup_right
  have step1 : I.radical + J.radical ≤ (I + J).radical := by
    apply sup_le
    · exact radical_mono _ _ le_sup_left
    · exact radical_mono _ _ le_sup_right
  have step2 : (I.radical + J.radical).radical ≤ (I + J).radical.radical := radical_mono _ _ step1
  apply le_antisymm
  · intro x hx
    obtain ⟨ n, hn ⟩ := hx
    use n
    exact key hn
  · rw [radical_radical] at step2
    exact step2


/-- (vi) If `P` is prime, then `r(Pⁿ) = P` for all `n > 0` -/
theorem radical_prime_pow (hP : P.IsPrime) (n : ℕ) (hn : 0 < n) : (P ^ n).radical = P := by
  apply le_antisymm
  · intro x hx
    obtain ⟨ m, hm ⟩ := hx
    exact hP.mem_of_pow_mem m (Ideal.pow_le_self hn.ne' hm)
  · intro x hx
    use n
    exact Ideal.pow_mem_pow hx n

end Radicals

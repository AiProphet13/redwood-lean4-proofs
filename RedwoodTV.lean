import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The quantitative impossibility bound (total variation form)

For a (randomised) verifier that accepts evidence `i` with probability `v i`, owner evidence distributed as `p` and
attacker evidence distributed as `q` on a finite set:

    (owner rejection probability) + (attacker acceptance probability)  >=  1 - TV(p, q)

and the bound is attained.  With TV = 0 (the attacker can reproduce the owner's evidence exactly) the two errors sum
to at least 1: no verifier is both complete and sound.  This says nothing about why TV would be 0 for a real system:
that needs the impossibility conditions I1 to I4 (NOT the six hypotheses of RedwoodAuthority.lean): I1 the verifier
sees only the public state and the request; I2 the adversary can compute the legacy key; I3 nothing in the public state
commits to a secret the adversary lacks; I4 the owner's intended request can be imitated.  The indistinguishability
argument itself is not new: a published statement with a bound exists (Jin et al., arXiv:2611.25663, Proposition
1(b), read by a reviewer).  Core facts about real numbers and finite sums only; no axioms beyond Mathlib's standard
ones (printed at the end).
-/

namespace RedwoodTV

open Finset

variable {ι : Type*} [Fintype ι]

/-- Total variation distance between two finite distributions given as functions. -/
noncomputable def tv (p q : ι → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

theorem tv_self (p : ι → ℝ) : tv p p = 0 := by
  simp [tv]

/-- The advantage of any acceptance rule `v` (values in [0,1]) is at most TV. -/
theorem advantage_le_tv (p q v : ι → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) :
    (∑ i, p i * v i) - (∑ i, q i * v i) ≤ tv p q := by
  have key : ∀ i, (p i - q i) * v i ≤ ((p i - q i) + |p i - q i|) / 2 := by
    intro i
    rcases le_total 0 (p i - q i) with h | h
    · rw [abs_of_nonneg h]
      nlinarith [mul_nonneg h (sub_nonneg.mpr (hv1 i))]
    · rw [abs_of_nonpos h]
      nlinarith [mul_nonneg (neg_nonneg.mpr h) (hv0 i)]
  calc (∑ i, p i * v i) - (∑ i, q i * v i)
      = ∑ i, (p i - q i) * v i := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
    _ ≤ ∑ i, ((p i - q i) + |p i - q i|) / 2 := Finset.sum_le_sum (fun i _ => key i)
    _ = ((∑ i, p i) - (∑ i, q i) + ∑ i, |p i - q i|) / 2 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = tv p q := by
        rw [hp, hq]
        unfold tv
        ring

/-- The error-sum form: `1 - TV <= (owner rejected) + (attacker accepted)`. -/
theorem error_sum_ge (p q v : ι → ℝ)
    (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) :
    1 - tv p q ≤ (1 - ∑ i, p i * v i) + ∑ i, q i * v i := by
  have := advantage_le_tv p q v hp hq hv0 hv1
  linarith

/-- Indistinguishable evidence: the two errors sum to at least 1. -/
theorem error_sum_ge_one_of_equal (p v : ι → ℝ)
    (hp : ∑ i, p i = 1) (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1) :
    1 ≤ (1 - ∑ i, p i * v i) + ∑ i, p i * v i := by
  have := error_sum_ge p p v hp hp hv0 hv1
  rw [tv_self] at this
  linarith

/-- The bound is attained: some acceptance rule has advantage exactly TV (accept where the owner is likelier). -/
theorem tv_attained (p q : ι → ℝ) (hp : ∑ i, p i = 1) (hq : ∑ i, q i = 1) :
    ∃ v : ι → ℝ, (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ 1) ∧
      (∑ i, p i * v i) - (∑ i, q i * v i) = tv p q := by
  classical
  refine ⟨fun i => if q i < p i then 1 else 0, ?_, ?_, ?_⟩
  · intro i
    show (0:ℝ) ≤ if q i < p i then 1 else 0
    split_ifs <;> norm_num
  · intro i
    show (if q i < p i then 1 else 0 : ℝ) ≤ 1
    split_ifs <;> norm_num
  · have key : ∀ i, (p i - q i) * (if q i < p i then (1:ℝ) else 0) = ((p i - q i) + |p i - q i|) / 2 := by
      intro i
      by_cases h : q i < p i
      · have h1 : |p i - q i| = p i - q i := abs_of_pos (sub_pos.mpr h)
        have h2 : (if q i < p i then (1:ℝ) else 0) = 1 := by simp [h]
        rw [h2, h1]
        ring
      · have h1 : |p i - q i| = -(p i - q i) := abs_of_nonpos (sub_nonpos.mpr (not_lt.mp h))
        have h2 : (if q i < p i then (1:ℝ) else 0) = 0 := by simp [h]
        rw [h2, h1]
        ring
    calc (∑ i, p i * (if q i < p i then (1:ℝ) else 0)) - (∑ i, q i * (if q i < p i then (1:ℝ) else 0))
        = ∑ i, (p i - q i) * (if q i < p i then (1:ℝ) else 0) := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun i _ => by ring)
      _ = ∑ i, ((p i - q i) + |p i - q i|) / 2 := Finset.sum_congr rfl (fun i _ => key i)
      _ = ((∑ i, p i) - (∑ i, q i) + ∑ i, |p i - q i|) / 2 := by
          rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = tv p q := by
          rw [hp, hq]
          unfold tv
          ring

end RedwoodTV

#print axioms RedwoodTV.advantage_le_tv
#print axioms RedwoodTV.error_sum_ge
#print axioms RedwoodTV.error_sum_ge_one_of_equal
#print axioms RedwoodTV.tv_attained

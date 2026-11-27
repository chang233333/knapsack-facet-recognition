import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith

open scoped BigOperators

namespace KnapsackMidpoint

def prefixSum (f : ℕ → ℚ) (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, f i

/-- Pair lower indices with upper indices at equal offsets from their range starts. -/
theorem prefix_gap (f : ℕ → ℚ) (m k : ℕ) (hk : k ≤ m) :
    prefixSum f (m - k) + prefixSum f (m + k) - 2 * prefixSum f m =
      ∑ r ∈ Finset.range k, (f (m + r) - f (m - k + r)) := by
  have low := Finset.sum_range_add f (m - k) k
  have high := Finset.sum_range_add f m k
  rw [Nat.sub_add_cancel hk] at low
  unfold prefixSum
  rw [Finset.sum_sub_distrib]
  linarith

/-- The slack needed for two failing swaps exceeds the entire Jensen gap. -/
theorem at_most_one_missing {Pair : Type*} [DecidableEq Pair]
    {s : Finset Pair} {w : Pair → ℚ} {usable : Pair → Prop} {slack : ℚ}
    (hnonneg : ∀ p ∈ s, 0 ≤ w p)
    (hgap : ∑ p ∈ s, w p ≤ 2 * slack)
    (husable : ∀ p ∈ s, w p ≤ slack → usable p)
    {p q : Pair} (hp : p ∈ s) (hq : q ∈ s)
    (hbadp : ¬ usable p) (hbadq : ¬ usable q) : p = q := by
  by_contra hne
  have hsub : ({p, q} : Finset Pair) ⊆ s := by
    intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl
    · exact hp
    · exact hq
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i hi _ => hnonneg i hi)
  rw [Finset.sum_pair hne] at hsum
  have hpgt : slack < w p := lt_of_not_ge (fun h => hbadp (husable p hp h))
  have hqgt : slack < w q := lt_of_not_ge (fun h => hbadq (husable q hq h))
  linarith

private theorem sum_missing_value {Pair : Type*} [DecidableEq Pair]
    {s : Finset Pair} {w δ : Pair → ℚ} {usable : Pair → Prop} {slack : ℚ}
    (hnonneg : ∀ p ∈ s, 0 ≤ w p) (hgap : ∑ p ∈ s, w p ≤ 2 * slack)
    (husable : ∀ p ∈ s, w p ≤ slack → usable p) (hzero : ∀ p, usable p → δ p = 0)
    {bad : Pair} (hb : bad ∈ s) (hbad : ¬ usable bad) :
    (∑ p ∈ s, δ p) = δ bad := by
  apply Finset.sum_eq_single bad
  · intro i hi hine
    apply hzero
    by_contra hn
    exact hine (at_most_one_missing hnonneg hgap husable hi hb hn hbad)
  · intro h
    exact (h hb).elim

/-- An affine functional vanishing on the light-swap directions and the chosen
    representatives vanishes on every feasible prefix. -/
theorem vanishes_on_all_profiles {Profile Pair : Type*} [DecidableEq Pair]
    (feasible : Set Profile) (order : Profile → ℕ)
    (anchor mid : Profile → Profile) (value slack : Profile → ℚ)
    (pairs : Profile → Finset Pair) (weight difference : Pair → ℚ) (usable : Pair → Prop)
    (hanchor : ∀ z ∈ feasible, value (anchor z) = 0)
    (hmid : ∀ z ∈ feasible, mid z ∈ feasible ∧
      (value (mid z) = 0 ∨ order (mid z) < order z))
    (hcost : ∀ z ∈ feasible, ∑ p ∈ pairs z, weight p ≤ 2 * slack z)
    (hnonneg : ∀ p, 0 ≤ weight p)
    (hswap : ∀ z ∈ feasible, ∀ p ∈ pairs z, weight p ≤ slack z → usable p)
    (hzero : ∀ p, usable p → difference p = 0)
    (hgap : ∀ z ∈ feasible, value z + value (anchor z) - 2 * value (mid z) =
      ∑ p ∈ pairs z, difference p)
    (hrep : ∀ z ∈ feasible, ∀ p ∈ pairs z, ∃ y ∈ feasible,
      order y ≤ order z ∧ value y = 0 ∧ p ∈ pairs y) :
    ∀ z ∈ feasible, value z = 0 := by
  intro z
  refine (measure order).wf.induction
    (C := fun z => z ∈ feasible → value z = 0) z ?_
  intro x ih hx
  have known_mid (u : Profile) (hu : u ∈ feasible) (hle : order u ≤ order x) :
      value (mid u) = 0 := by
    obtain ⟨hfeas, he⟩ := hmid u hu
    rcases he with he | he
    · exact he
    · exact ih (mid u) (lt_of_lt_of_le he hle) hfeas
  have hxm := known_mid x hx (le_refl _)
  by_cases h : ∃ bad ∈ pairs x, ¬ usable bad
  · obtain ⟨bad, hb, hbad⟩ := h
    obtain ⟨y, hy, hle, hval, hyb⟩ := hrep x hx bad hb
    have hym := known_mid y hy hle
    have hxsum := sum_missing_value (fun p _ => hnonneg p) (hcost x hx)
      (hswap x hx) hzero hb hbad
    have hysum := sum_missing_value (fun p _ => hnonneg p) (hcost y hy)
      (hswap y hy) hzero hyb hbad
    linarith [hgap x hx, hgap y hy, hanchor x hx, hanchor y hy]
  · have hxsum : (∑ p ∈ pairs x, difference p) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      apply hzero
      by_contra hbad
      exact h ⟨p, hp, hbad⟩
    linarith [hgap x hx, hanchor x hx]

#print axioms prefix_gap
#print axioms at_most_one_missing
#print axioms vanishes_on_all_profiles

end KnapsackMidpoint

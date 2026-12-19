import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Vector
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Finset
noncomputable section
namespace GroupAnd
open scoped Classical

variable {ι : Type}

/-- A finite menu of colors with a bound for each color. -/
theorem fibers {β : Type} [DecidableEq β] (s : Finset ι) (t : Finset β) (f : ι → β)
    (k : ℕ) (hf : ∀ x ∈ s, f x ∈ t)
    (h : ∀ a ∈ t, (s.filter (fun x => f x = a)).card ≤ k) :
    s.card ≤ t.card * k := by
  calc
    _ = ∑ a ∈ t, (s.filter (fun x => f x = a)).card := card_eq_sum_card_fiberwise hf
    _ ≤ ∑ _a ∈ t, k := sum_le_sum h
    _ = _ := by simp

/-- Only outgoing conflicts are charged. Orders can differ between segments. -/
theorem choose_free (R : ι → ι → Prop) (k : ℕ) (s : Finset ι) (n : ℕ)
    (hdeg : ∀ x ∈ s, (s.filter (R x)).card ≤ k)
    (hs : (n - 1) * (1 + 2*k) < s.card) :
    ∃ t ⊆ s, t.card = n ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ R x y := by
  induction n generalizing s with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ n ih =>
    have ne : s.Nonempty := card_pos.mp (by omega)
    have avg : ∑ x ∈ s, (s.filter (fun y => R y x)).card ≤ ∑ _x ∈ s, k := by
      simp only [card_filter]
      rw [sum_comm]
      apply sum_le_sum
      intro x hx
      simpa only [card_filter] using hdeg x hx
    obtain ⟨x,hx,hsmall⟩ := exists_le_of_sum_le ne avg
    by_cases hn : n = 0
    · subst n
      exact ⟨{x}, singleton_subset_iff.mpr hx, by simp, by simp⟩
    let bad := insert x (s.filter (R x) ∪ s.filter (fun y => R y x))
    have bc : bad.card ≤ 1 + 2*k := by
      have := card_insert_le x (s.filter (R x) ∪ s.filter (fun y => R y x))
      have hu := card_union_le (s.filter (R x)) (s.filter (fun y => R y x))
      have ho := hdeg x hx
      dsimp only [bad]
      omega
    have sub : s \ bad ⊆ s := sdiff_subset
    have hc : (n-1) * (1 + 2*k) < (s \ bad).card := by
      have e := card_sdiff_add_card_inter s bad
      have j : (s ∩ bad).card ≤ bad.card := card_le_card inter_subset_right
      rw [Nat.succ_sub_one, show n = n-1+1 from by omega, Nat.succ_mul] at hs
      omega
    obtain ⟨t,ht,ct,free⟩ := ih _ (fun y hy => le_trans
      (card_le_card (filter_subset_filter _ sub)) (hdeg y (sub hy))) hc
    have ok (y) (hy : y ∈ t) : y ≠ x ∧ ¬R x y ∧ ¬R y x := by
      have := (mem_sdiff.mp (ht hy)).2
      simpa [bad, sub (ht hy)] using this
    have xx : x ∉ t := fun h => (ok x h).1 rfl
    refine ⟨insert x t, insert_subset hx (ht.trans sub), by simp [xx,ct], ?_⟩
    intro a ha b hb hne
    rcases mem_insert.mp ha with ea|ma <;> rcases mem_insert.mp hb with eb|mb
    · exact (hne (ea.trans eb.symm)).elim
    · exact ea.symm ▸ (ok _ mb).2.1
    · exact eb.symm ▸ (ok _ ma).2.2
    · exact free _ ma _ mb hne
end GroupAnd

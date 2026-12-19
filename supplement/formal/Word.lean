import SparseSelection

open Finset
noncomputable section
namespace GroupAnd
open scoped Classical

variable {ι : Type}
variable {G : Type}

abbrev Word (ι G : Type) := List (ι × G)

/-- Ordered subsequence carried by one name, including identity letters. -/
def traceOf (x : ι) : Word ι G → List G
  | [] => []
  | (y,a)::w => if y = x then a :: traceOf x w else traceOf x w

@[simp] theorem tr_append (x : ι) (u w : Word ι G) :
    traceOf x (u ++ w) = traceOf x u ++ traceOf x w := by
  induction u with
  | nil => simp [traceOf]
  | cons i _ ih => rcases i with ⟨y,a⟩; by_cases e : y = x <;> simp [traceOf,e,ih]

/-- Last occurrence counted from one. Zero denotes absence. -/
def finish (x : ι) : Word ι G → ℕ
  | [] => 0
  | (y,_)::w => if finish x w = 0 ∧ y ≠ x then 0 else finish x w + 1

theorem absent (x : ι) (w : Word ι G) :
    finish x w = 0 ↔ traceOf x w = [] := by
  induction w with
  | nil => simp [finish,traceOf]
  | cons i w ih =>
    rcases i with ⟨y,a⟩
    by_cases e : y = x
    · simp [finish,traceOf,e]
    · simp [finish,traceOf,e,← ih]

theorem suffix (x : ι) (w : Word ι G) (k : ℕ) :
    traceOf x (w.drop k) = [] ↔ finish x w ≤ k := by
  induction w generalizing k with
  | nil => simp [finish,traceOf]
  | cons i w ih =>
    rcases i with ⟨y,a⟩
    cases k with
    | zero => simp [← absent]
    | succ k =>
      rw [List.drop_succ_cons, ih, finish]
      split <;> omega

theorem finish_unique {x y : ι} (w : Word ι G)
    (pos : finish x w ≠ 0) (e : finish x w = finish y w) : x = y := by
  induction w with
  | nil => exact (pos rfl).elim
  | cons i w ih =>
    rcases i with ⟨z,a⟩
    rw [finish] at pos
    rw [finish,finish] at e
    by_cases h : finish x w = 0 ∧ z ≠ x
    · exact (pos (if_pos h)).elim
    rw [if_neg h] at e
    split at e
    · omega
    next h' =>
      by_cases u : finish x w = 0
      · have v : finish y w = 0 := by omega
        simp [u] at h
        simp [v] at h'
        exact h.symm.trans h'
      exact ih u (by omega)

def crosses (u v : Word ι G) (y : ι) :=
  traceOf y u ≠ [] ∧ traceOf y v ≠ []

def arc (w : Word ι G) (x y : ι) :=
  crosses (w.take (finish x w)) (w.drop (finish x w)) y

variable [Monoid G]

/-- Erase instructions of the other names, preserving the product order. -/
def product (s : Finset ι) : Word ι G → G
  | [] => 1
  | (y,a)::w => if y ∈ s then a * product s w else product s w

@[simp] theorem pr_append (s : Finset ι) (u w : Word ι G) :
    product s (u ++ w) = product s u * product s w := by
  induction u with
  | nil => simp [product]
  | cons i _ ih => rcases i with ⟨y,a⟩; by_cases e : y ∈ s <;> simp [product,e,ih,mul_assoc]

theorem pr_empty (w : Word ι G) : product ∅ w = 1 := by
  induction w with
  | nil => rfl
  | cons i _ ih => rcases i with ⟨y,a⟩; simp [product,ih]

theorem pr_erase {x : ι} (s : Finset ι) (w : Word ι G) (h : traceOf x w = []) :
    product s w = product (s.erase x) w := by
  induction w with
  | nil => rfl
  | cons i _ ih =>
    rcases i with ⟨y,a⟩
    by_cases e : y = x
    · simp [traceOf,e] at h
    simp [traceOf,e] at h
    simp [product,e,ih h]

theorem pr_single (x : ι) (w : Word ι G) :
    product {x} w = (traceOf x w).prod := by
  induction w with
  | nil => rfl
  | cons i _ ih => rcases i with ⟨y,a⟩; by_cases e : y = x <;> simp [product,e,ih,traceOf]

theorem pr_void (s : Finset ι) (w : Word ι G)
    (no : ∀ y ∈ s, traceOf y w = []) : product s w = 1 := by
  induction s using Finset.induction_on with
  | empty => exact pr_empty w
  | @insert x t hx ih =>
    rw [pr_erase _ _ (no x (mem_insert_self _ _)), erase_insert hx]
    exact ih (fun y hy => no y (mem_insert_of_mem hy))

theorem pr_only (s : Finset ι) (w : Word ι G) (x : ι) (hx : x ∈ s)
    (no : ∀ y ∈ s.erase x, traceOf y w = []) :
    product s w = (traceOf x w).prod := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    rcases i with ⟨y,a⟩
    have ne : ∀ z ∈ s.erase x, y ≠ z := by
      intro z hz e
      simpa [traceOf,e] using no z hz
    have tail := ih (fun z hz => by simpa [traceOf,ne z hz] using no z hz)
    by_cases e : y = x
    · simp [product,traceOf,e,hx,tail]
    have ny : y ∉ s := fun h => ne y (mem_erase.mpr ⟨e,h⟩) rfl
    simp [product,traceOf,e,ny,tail]

/-- Peel the earliest finishing run. The residual induction keeps the
    original word, erasing one name rather than moving any letters. -/
theorem runs (s : Finset ι) (w : Word ι G) (a : List G) (ha : a ≠ [])
    (eq : ∀ y ∈ s, traceOf y w = a)
    (free : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬arc w x y) :
    product s w = a.prod ^ s.card := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · subst s
      simp [pr_empty]
    obtain ⟨x, hx, first⟩ := s.exists_min_image (fun z => finish z w) h
    have smaller := erase_ssubset hx
    have ih' := ih _ smaller (fun y hy => eq y (mem_of_mem_erase hy))
      (fun y hy z hz => free y (mem_of_mem_erase hy) z (mem_of_mem_erase hz))
    let k := finish x w
    have last : traceOf x (w.drop k) = [] := (suffix _ _ _).mpr le_rfl
    have tx : traceOf x (w.take k) = a := by
      have := tr_append x (w.take k) (w.drop k)
      simpa only [List.take_append_drop, eq x hx,last,List.append_nil] using this.symm
    have no (y) (hy : y ∈ s.erase x) : traceOf y (w.take k) = [] := by
      obtain ⟨ne, mem⟩ := mem_erase.mp hy
      by_contra bad
      apply free x hx y mem ne.symm
      refine ⟨bad,fun e => ne.symm (finish_unique w ?_ (le_antisymm (first y mem)
        ((suffix y w k).mp e)))⟩
      rw [Ne,absent, eq x hx]
      exact ha
    have split (b : Finset ι) :
        product b w = product b (w.take k) * product b (w.drop k) := by
      rw [← pr_append, List.take_append_drop]
    have tail : product s (w.drop k) = product (s.erase x) w := by
      rw [pr_erase _ _ last, split (s.erase x), pr_void _ _ no, one_mul]
    rw [split s, pr_only _ _ x hx no, tx, tail, ih', ←pow_succ',
      card_erase_add_one hx]
end GroupAnd

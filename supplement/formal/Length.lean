import Cuts

open Finset
noncomputable section
namespace GroupAnd
open scoped Classical
variable {ι G : Type} [Group G]

abbrev Program (ι G : Type) := List (ι × (Bool → G))

def eval (b : ι → Bool) : Program ι G → G
  | [] => 1
  | (x,f)::p => f (b x) * eval b p

def ComputesAND (p : Program ι G) (accept : Set G) :=
  ∀ b, eval b p ∈ accept ↔ ∀ i, b i = true

def flipped (s : Finset ι) (i : ι) : Bool := if i ∈ s then false else true

/-- The accumulator is the product on the all-true prefix. -/
def normalize (a : G) : Program ι G → Word ι G
  | [] => []
  | (x,f)::p => (x, a * f false * (a * f true)⁻¹) :: normalize (a * f true) p

@[simp] theorem length_normal (a : G) (p : Program ι G) :
    (normalize a p).length = p.length := by
  induction p generalizing a with
  | nil => rfl
  | cons i _ ih => rcases i with ⟨x,f⟩; simp [normalize,ih]

theorem normalize_eval (a : G) (p : Program ι G) (s : Finset ι) :
    product s (normalize a p) * (a * eval (fun _ => true) p) =
    a * eval (flipped s) p := by
  induction p generalizing a with
  | nil => simp [product,normalize,eval]
  | cons i p ih =>
    rcases i with ⟨x,f⟩
    rw [normalize,product,eval,eval,←mul_assoc a (f true)]
    by_cases e : x ∈ s
    · rw [if_pos e, mul_assoc, ih, ←mul_assoc, mul_assoc _ _ (a * f true),
        inv_mul_cancel, mul_one]
      simp [flipped,e,mul_assoc]
    · rw [if_neg e, ih]
      simp [flipped,e,mul_assoc]

/-- No nonempty subset of the names may have identity product. -/
def Rigid (w : Word ι G) := ∀ s : Finset ι, s.Nonempty → product s w ≠ 1

theorem rigid_of_and {p : Program ι G} {accept : Set G} (h : ComputesAND p accept) :
    Rigid (normalize 1 p) := by
  intro s hs bad
  have e := normalize_eval 1 p s
  rw [bad,one_mul,one_mul,one_mul] at e
  have ok : eval (flipped s) p ∈ accept := e ▸ (h _).mpr (fun _ => rfl)
  obtain ⟨x,hx⟩ := hs
  have := (h _).mp ok x
  simp [flipped,hx] at this

theorem positive_reads {w : Word ι G} (h : Rigid w) (i : ι) :
    0 < (traceOf i w).length := by
  apply List.length_pos_of_ne_nil
  intro e
  apply h {i} (singleton_nonempty i)
  rw [pr_single,e,List.prod_nil]

def Key (u : List G) (r : ℕ) : Fin r → G :=
  if e : r = u.length then fun i => u.get (i.cast e) else fun _ => 1

theorem decode_key (u : List G) (r : ℕ) (e : u.length = r) :
    List.ofFn (Key u r) = u := by
  subst r
  simp [Key]

theorem class_bound {w : Word ι G} (h : Rigid w) (q : ℕ) (pos : 0 < q)
    (pow : ∀ g : G, g ^ q = 1) (s : Finset ι) (a : List G)
    (same : ∀ x ∈ s, traceOf x w = a) :
    s.card ≤ bound q (a.length-1) := by
  by_contra! lt
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < s.card by omega)
  have nz : a ≠ [] := by
    have := positive_reads h x
    rw [same x hx] at this
    exact List.ne_nil_of_length_pos this
  let b : Block ι G := ⟨w,a⟩
  have ok : ∀ z ∈ [b], Valid s z := by
    intro z hz
    rw [List.mem_singleton.mp hz]
    exact ⟨nz,same⟩
  obtain ⟨t,_,ct,split⟩ := simultaneous [b] s q ok (by simpa [cost,b] using lt)
  apply h t (card_pos.mp (by omega))
  exact (split b (by simp)).identity (by rw [ct]; exact pow)

variable [Fintype G]

theorem frequency {w : Word ι G} (h : Rigid w) (q : ℕ) (pos : 0 < q)
    (pow : ∀ g : G, g ^ q = 1) (s : Finset ι) (r : ℕ)
    (len : ∀ x ∈ s, (traceOf x w).length = r) :
    s.card ≤ Fintype.card G ^ r * bound q (r-1) := by
  have eq : (univ : Finset (Fin r → G)).card = Fintype.card G ^ r := by
    simp [Fintype.card_fun]
  rw [←eq]
  apply fibers s _ (fun x => Key (traceOf x w) r) _ (fun x _ => mem_univ _)
  intro f _
  have hu : (List.ofFn f).length = r := List.length_ofFn f
  have same : ∀ x ∈ s.filter (fun x => Key (traceOf x w) r = f), traceOf x w = List.ofFn f := by
    intro x hx
    obtain ⟨m,e⟩ := mem_filter.mp hx
    rw [←e,decode_key _ r (len x m)]
  simpa only [hu] using class_bound h q pos pow _ _ same

def budget (g q : ℕ) : ℕ → ℕ
  | 0 => 0
  | t+1 => budget g q t + g^(t+1)*bound q t

theorem few {w : Word ι G} (h : Rigid w) (q : ℕ) (pos : 0 < q)
    (pow : ∀ g : G, g ^ q = 1) (s : Finset ι) (t : ℕ)
    (len : ∀ x ∈ s, (traceOf x w).length ≤ t) :
    s.card ≤ budget (Fintype.card G) q t := by
  induction t generalizing s with
  | zero =>
    have : s = ∅ := eq_empty_of_forall_not_mem (fun x hx =>
      (not_lt_of_ge (len x hx)) (positive_reads h x))
    simp [this]
  | succ t ih =>
    let a := s.filter (fun x => (traceOf x w).length ≤ t)
    let b := s.filter (fun x => (traceOf x w).length = t+1)
    have sub : s ⊆ a ∪ b := by
      intro x hx
      have := len x hx
      simp only [a,b,mem_union,mem_filter,hx,true_and]
      omega
    rw [budget]
    exact (card_le_card sub).trans ((card_union_le a b).trans (Nat.add_le_add
      (ih a (fun _ m => (mem_filter.mp m).2))
      (frequency h q pos pow b (t+1) (fun _ m => (mem_filter.mp m).2))))

variable [Fintype ι]

omit [Group G] [Fintype G] in
theorem sum_reads (w : Word ι G) :
    (∑ x : ι, (traceOf x w).length) = w.length := by
  induction w with
  | nil => simp [traceOf]
  | cons i w ih =>
    rcases i with ⟨y,a⟩
    have eq (x : ι) : (traceOf x ((y,a)::w)).length =
        (traceOf x w).length + (if y = x then 1 else 0) := by
      by_cases e : y = x <;> simp [traceOf,e]
    simp only [eq, sum_add_distrib, ih, sum_ite_eq, mem_univ, if_true, List.length_cons]

theorem finite_bound {p : Program ι G} {accept : Set G} (h : ComputesAND p accept)
    (q : ℕ) (pos : 0 < q) (pow : ∀ g : G, g ^ q = 1) (t : ℕ) :
    (Fintype.card ι - budget (Fintype.card G) q t) * (t+1) ≤ p.length := by
  let w := normalize 1 p
  let light := univ.filter (fun x => (traceOf x w).length ≤ t)
  let heavy := univ \ light
  have cap : light.card ≤ budget (Fintype.card G) q t :=
    few (rigid_of_and h) q pos pow _ _ (fun _ m => (mem_filter.mp m).2)
  have low : Fintype.card ι - budget (Fintype.card G) q t ≤ heavy.card := by
    have e : heavy.card + light.card = Fintype.card ι := by
      simpa [heavy] using card_sdiff_add_card_inter univ light
    omega
  calc
    _ ≤ heavy.card * (t+1) := Nat.mul_le_mul_right _ low
    _ = ∑ _x ∈ heavy, (t+1) := by simp
    _ ≤ ∑ x ∈ heavy, (traceOf x w).length := by
      apply sum_le_sum
      intro x hx
      have := (mem_sdiff.mp hx).2
      simp [light] at this
      exact this
    _ ≤ ∑ x : ι, (traceOf x w).length := sum_le_sum_of_subset (subset_univ _)
    _ = _ := by rw [sum_reads]; exact length_normal _ _

theorem all_groups {p : Program ι G} {accept : Set G} (h : ComputesAND p accept) (t : ℕ) :
    (Fintype.card ι - budget (Fintype.card G) (Fintype.card G) t) * (t+1) ≤ p.length :=
  finite_bound h _ Fintype.card_pos (fun _ => pow_card_eq_one) t

end GroupAnd

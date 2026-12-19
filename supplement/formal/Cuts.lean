import Word

open Finset
noncomputable section
namespace GroupAnd
open scoped Classical
variable {ι G : Type}

/-- A piece has a common nonempty ordered track and no crossing at
    another retained name's last occurrence. Refine by concatenation. -/
inductive Pieces (s : Finset ι) : Word ι G → Prop where
  | one (w : Word ι G) (u : List G) (pos : u ≠ [])
      (same : ∀ x ∈ s, traceOf x w = u)
      (free : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ¬arc w x y) : Pieces s w
  | join {w v : Word ι G} : Pieces s w → Pieces s v → Pieces s (w ++ v)

theorem Pieces.identity [Monoid G] {s : Finset ι} {w : Word ι G}
    (h : Pieces s w) (order : ∀ g : G, g ^ s.card = 1) : product s w = 1 := by
  induction h with
  | one w u pos eq free => rw [runs s w u pos eq free, order]
  | join _ _ ih jh => rw [pr_append, ih, jh, one_mul]

structure Block (ι G : Type) where
  word : Word ι G
  track : List G

def Valid (s : Finset ι) (b : Block ι G) :=
  b.track ≠ [] ∧ ∀ x ∈ s, traceOf x b.word = b.track

def cost : List (Block ι G) → ℕ
  | [] => 0
  | b::w => (b.track.length - 1) + cost w

@[simp] theorem cost_append (w v : List (Block ι G)) : cost (w ++ v) = cost w + cost v := by
  induction w <;> simp [cost, *, Nat.add_assoc]

def bound (q : ℕ) : ℕ → ℕ
  | 0 => q - 1
  | d+1 => (q-1) * (1 + 2*(d+1)*bound q d)

theorem bound_eq (q d : ℕ) : bound q d = (q-1) * (1 + 2*(d * bound q (d-1))) := by
  cases d <;> simp [bound,mul_assoc]

def link (w : List (Block ι G)) (x y : ι) := ∃ b ∈ w, arc b.word x y

theorem link_count (w : List (Block ι G)) (s : Finset ι) (x : ι) (K : ℕ)
    (h : ∀ b ∈ w, (s.filter (arc b.word x)).card ≤ (b.track.length - 1)*K) :
    (s.filter (link w x)).card ≤ cost w * K := by
  induction w with
  | nil => simp [cost, show link ([] : List (Block ι G)) x = (fun _ => False) from by funext y; simp [link]]
  | cons b w ih =>
    have sub : s.filter (link (b::w) x) ⊆ s.filter (arc b.word x) ∪ s.filter (link w x) := by
      intro y hy
      obtain ⟨mem,z,hz,hit⟩ := mem_filter.mp hy
      rcases List.mem_cons.mp hz with rfl|hz
      · exact mem_union_left _ (mem_filter.mpr ⟨mem,hit⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem,z,hz,hit⟩)
    rw [cost,add_mul]
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add (h b (by simp)) (ih (fun z hz => h z (List.mem_cons_of_mem _ hz)))))

def part (s : Finset ι) (u v : Word ι G) (j : ℕ) : Finset ι :=
  (s.filter (crosses u v)).filter fun y => (traceOf y u).length - 1 = j

theorem parts (u v : Word ι G) (a : List G) (s : Finset ι)
    (eq : ∀ y ∈ s, traceOf y (u ++ v) = a) (K : ℕ)
    (cap : ∀ j ∈ range (a.length - 1), (part s u v j).card ≤ K) :
    (s.filter (crosses u v)).card ≤ (a.length - 1)*K := by
  rw [← card_range (a.length-1)]
  apply fibers _ _ (fun y => (traceOf y u).length-1) _ _ cap
  intro y hy
  obtain ⟨m,hu,hv⟩ := mem_filter.mp hy
  have e := eq y m
  rw [tr_append] at e
  have length_sum := congrArg List.length e
  rw [List.length_append] at length_sum
  have left_pos := List.length_pos_of_ne_nil hu
  have := List.length_pos_of_ne_nil hv
  rw [mem_range]
  dsimp only
  omega

theorem fracture (u v : Word ι G) (a : List G) (s : Finset ι)
    (eq : ∀ y ∈ s, traceOf y (u ++ v) = a)
    (j : ℕ) (hj : j ∈ range (a.length-1)) :
    Valid (part s u v j) ⟨u, a.take (j+1)⟩ ∧
    Valid (part s u v j) ⟨v, a.drop (j+1)⟩ := by
  have hx (x) (h : x ∈ part s u v j) :
      traceOf x u = a.take (j+1) ∧ traceOf x v = a.drop (j+1) := by
    obtain ⟨h1,h2⟩ := mem_filter.mp h
    obtain ⟨hm,h3,_⟩ := mem_filter.mp h1
    have e := eq x hm
    rw [tr_append] at e
    have : 0 < (traceOf x u).length := List.length_pos_of_ne_nil h3
    rw [←e, show j+1 = (traceOf x u).length by omega,List.take_left,List.drop_left]
    exact ⟨rfl,rfl⟩
  rw [mem_range] at hj
  refine ⟨⟨?_,fun x h => (hx x h).1⟩,⟨?_,fun x h => (hx x h).2⟩⟩
  · intro h
    have z := congrArg List.length (show a.take (j+1) = [] from h)
    rw [List.length_take,List.length_nil] at z
    omega
  · intro h
    have z := congrArg List.length (show a.drop (j+1) = [] from h)
    rw [List.length_drop,List.length_nil] at z
    omega

def Success (s : Finset ι) (q : ℕ) (w : List (Block ι G)) :=
  ∃ t ⊆ s, t.card = q ∧ ∀ b ∈ w, Pieces t b.word

/-- Refine one segment, simultaneously restricting all the other ones. -/
theorem refine_one (p r : List (Block ι G)) (b : Block ι G) (s : Finset ι) (q k j : ℕ)
    (good : ∀ z ∈ p ++ b :: r, Valid s z) (hj : j ∈ range (b.track.length-1))
    (ih : ∀ (w : List (Block ι G)) (t : Finset ι),
      cost w + 1 = cost (p ++ b :: r) → (∀ z ∈ w, Valid t z) →
      bound q (cost w) < t.card → Success t q w)
    (bad : ¬Success s q (p ++ b :: r)) :
    (part s (b.word.take k) (b.word.drop k) j).card ≤
      bound q (cost (p ++ b :: r) - 1) := by
  let u := b.word.take k
  let v := b.word.drop k
  let l : Block ι G := ⟨u, b.track.take (j+1)⟩
  let h : Block ι G := ⟨v, b.track.drop (j+1)⟩
  let t := part s u v j
  have sub : t ⊆ s := fun _ m => (mem_filter.mp (mem_filter.mp m).1).1
  have eq : u ++ v = b.word := List.take_append_drop _ _
  have fr : Valid t l ∧ Valid t h := fracture u v b.track s
    (by rw [eq]; exact (good b (by simp)).2) j hj
  have dec : cost (p ++ l::h::r) + 1 = cost (p ++ b::r) := by
    rw [mem_range] at hj
    simp only [cost_append, cost, l,h, List.length_take,List.length_drop]
    omega
  have gv (z) (hz : z ∈ p ++ b :: r) : Valid t z :=
    ⟨(good z hz).1,fun y hy => (good z hz).2 y (sub hy)⟩
  have nv (z) (hz : z ∈ p ++ l::h::r) : Valid t z := by
    simp only [List.mem_append, List.mem_cons] at hz
    rcases hz with m|rfl|rfl|m
    · exact gv _ (List.mem_append_left _ m)
    · exact fr.1
    · exact fr.2
    · exact gv _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  by_contra! lt
  rw [←dec, Nat.add_sub_cancel] at lt
  obtain ⟨a,suba,ca,ok⟩ := ih _ t dec nv lt
  apply bad
  refine ⟨a,suba.trans sub,ca,?_⟩
  intro z hz
  simp only [List.mem_append, List.mem_cons] at hz
  rcases hz with m|rfl|m
  · exact ok _ (by simp [m])
  · rw [←eq]
    exact .join (ok l (by simp)) (ok h (by simp))
  · exact ok _ (by simp [m])

theorem simultaneous (w : List (Block ι G)) (s : Finset ι) (q : ℕ)
    (good : ∀ z ∈ w, Valid s z) (big : bound q (cost w) < s.card) :
    Success s q w := by
  generalize ec : cost w = d at *
  induction d using Nat.strong_induction_on generalizing w s with
  | h d ih =>
    by_contra bad
    have degree (x : ι) (_ : x ∈ s) :
        (s.filter (link w x)).card ≤ d * bound q (d-1) := by
      rw [←ec]
      apply link_count
      intro b hb
      obtain ⟨p,r,rfl⟩ := List.append_of_mem hb
      apply parts (b.word.take (finish x b.word)) (b.word.drop (finish x b.word))
        b.track s (by rw [List.take_append_drop]; exact (good b (by simp)).2)
      intro j hj
      exact refine_one p r b s q _ j good hj (fun a t dec ga gt =>
        ih (cost a) (by omega) a t ga rfl gt) bad
    rw [bound_eq] at big
    obtain ⟨t,ts,ct,free⟩ := choose_free _ _ _ _ degree big
    refine bad ⟨t,ts,ct,?_⟩
    intro b hb
    exact .one _ _ (good b hb).1 (fun x hx => (good b hb).2 _ (ts hx))
      (fun x hx y hy ne ar => free x hx y hy ne ⟨b,hb,ar⟩)

end GroupAnd

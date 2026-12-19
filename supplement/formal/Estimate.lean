import Length
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity

noncomputable section
namespace GroupAnd
open Real

theorem exp_bound {g t : ℕ} (hg : 0 < g) (ht : 0 < t) (i : ℕ) (hi : i < t) :
    bound g i ≤ (3*g*t)^(i+1) := by
  induction i with
  | zero =>
    rw [bound, pow_one]
    exact (Nat.sub_le g 1).trans (by nlinarith [Nat.mul_le_mul_left g ht])
  | succ i ih =>
    have e := ih (by omega)
    rw [bound]
    calc
      _ ≤ g * (1 + 2*t*(3*g*t)^(i+1)) := by
        exact Nat.mul_le_mul (Nat.sub_le _ _) (Nat.add_le_add_left
          (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) e) 1)
      _ ≤ g * (3*t*(3*g*t)^(i+1)) := by
        apply Nat.mul_le_mul_left
        have z' : 1 ≤ t*(3*g*t)^(i+1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
        nlinarith
      _ = _ := by rw [pow_succ _ (i+1)]; ring

theorem exp_budget {g t : ℕ} (hg : 0 < g) (ht : 0 < t) :
    budget g g t ≤ ((3*g*g+1)*t)^t := by
  let A := g*(3*g*t)
  have step (i : ℕ) (hi : i ≤ t) : budget g g i ≤ (A+1)^i := by
    induction i with
    | zero => simp [budget]
    | succ i ih =>
      rw [budget]
      have m : g^(i+1) * bound g i ≤ A^(i+1) := by
        dsimp only [A]
        rw [mul_pow]
        exact Nat.mul_le_mul_left _ (exp_bound hg ht i (by omega))
      have u : A^i ≤ (A+1)^i := Nat.pow_le_pow_left (by omega) _
      rw [pow_succ A] at m
      rw [pow_succ (A+1)]
      nlinarith [ih (by omega),Nat.mul_le_mul_right A u]
  exact (step t le_rfl).trans (Nat.pow_le_pow_left (by dsimp only [A]; nlinarith) t)

/-- The same cutoff works for every prescribed positive error. -/
theorem cutoff {x C ε : ℝ} (hx' : 1 < x) (hx : 0 < log x) (hc : 0 < C)
    (he : 0 < ε) (he' : ε ≤ 1) (large : C ≤ ε * log (log x)) :
    ∃ t : ℕ, 0 < t ∧ (C*t)^t ≤ ε*x ∧ log x ≤ (t+1 : ℝ)*log (log x) := by
  have ll : 0 < log (log x) := by nlinarith
  let t := ⌊log x / log (log x)⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr ((one_le_div ll).mpr
    (by linarith [log_le_sub_one_of_pos hx]))
  have t1 : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have tu : (t : ℝ)*log (log x) ≤ log x :=
    (le_div_iff₀ ll).mp (Nat.floor_le (by positivity))
  have tl : log x ≤ (t+1 : ℝ)*log (log x) :=
    ((div_lt_iff ll).mp (Nat.lt_floor_add_one _)).le
  refine ⟨t,ht,?_,tl⟩
  have cmp : C*t ≤ ε * log x := by
    calc
      _ ≤ ε * log (log x) * t := mul_le_mul_of_nonneg_right large (by positivity)
      _ = ε * (t * log (log x)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left tu he.le
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow,log_mul he.ne' (by linarith)]
  have lc := log_le_log (by positivity) cmp
  rw [log_mul he.ne' hx.ne'] at lc
  nlinarith [mul_le_mul_of_nonneg_left lc (show 0 ≤ (t : ℝ) by positivity),
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr t1) (log_nonpos he.le he')]

variable {G : Type} [Group G] [Fintype G]

/-- Explicit real bound with a program-independent threshold. -/
theorem length_at {n : ℕ} {p : Program (Fin n) G} {accept : Set G}
    (h : ComputesAND p accept) (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 1 < (n : ℝ))
    (large : (↑(3 * Fintype.card G * Fintype.card G + 1 : ℕ) : ℝ) ≤
      ε * log (log n)) :
    (1 - ε) * n * log n / log (log n) ≤ (p.length : ℝ) := by
  let g := Fintype.card G
  let C := 3*g*g+1
  have cp : (0 : ℝ) < C := by dsimp [C]; positivity
  have ll : 0 < log (log n) := by
    have : (C : ℝ) ≤ ε * log (log n) := large
    nlinarith
  obtain ⟨t,ht,hb,htl⟩ := cutoff hn (log_pos hn) cp he he' large
  have top : (budget g g t : ℝ) ≤ ε * n := by
    refine le_trans ?_ hb
    exact_mod_cast exp_budget (show 0 < g from Fintype.card_pos) ht
  have le : budget g g t ≤ n := by
    have : (budget g g t : ℝ) ≤ n := top.trans (by nlinarith [(Nat.cast_nonneg (α := ℝ) n)])
    exact_mod_cast this
  have base := all_groups h t
  rw [Fintype.card_fin] at base
  have cast : ((n - budget g g t : ℕ) : ℝ) * (↑(t+1 : ℕ) : ℝ) ≤ p.length := by
    exact_mod_cast base
  rw [Nat.cast_sub le, Nat.cast_add, Nat.cast_one] at cast
  calc
    _ = (1-ε)*n * (log n / log (log n)) := by rw [mul_div_assoc]
    _ ≤ ((n : ℝ) - budget g g t) * (↑t+1) :=
      mul_le_mul (by nlinarith) ((div_le_iff₀ ll).mpr htl)
        (div_nonneg (log_pos hn).le ll.le) (sub_nonneg.mpr (by exact_mod_cast le))
    _ ≤ _ := cast

/-- Uniform over all programs, any number of rereads and any final test. -/
theorem main (G : Type) [Group G] [Fintype G] (ε : ℝ) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (p : Program (Fin n) G) (accept : Set G),
      ComputesAND p accept → (1 - ε) * n * log n / log (log n) ≤ (p.length : ℝ) := by
  let C := 3 * Fintype.card G * Fintype.card G + 1
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp ((C : ℝ) / ε)))
  refine ⟨N,?_⟩
  intro n hn p accept h
  have nn : exp (exp ((C : ℝ) / ε)) < n := lt_of_lt_of_le hN (by exact_mod_cast hn)
  have h1 : 1 < (n : ℝ) :=
    lt_trans (one_lt_exp_iff.mpr (exp_pos _)) nn
  apply length_at h ε he he' h1
  rw [mul_comm ε, ←div_le_iff₀ he, le_log_iff_exp_le (log_pos h1),
    le_log_iff_exp_le (by linarith : (0 : ℝ) < n)]
  exact nn.le

end GroupAnd

module

public import RankOne.Band
public import RankOne.Data
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

/-!
# Choose heights and control the stage polynomials

The j-th copy begins at 1 + j L + bⱼ. Here L is the column length and
bⱼ is the offset supplied by the finite theorem. This leaves space
at both ends. The lower margin will let the towers determine negative
as well as positive time coordinates.

Q s n describes the copies of tower s in tower n. Multiplication by
1 − z gives W s n, the polynomial of a difference of adjacent levels.
The two squared norms are exactly one and two.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

def rate (n : ℕ) : ℝ := (1/2 : ℝ)^n

lemma rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity
lemma rate_le (n : ℕ) : rate n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
lemma rate_succ (n : ℕ) : rate (n+1) = rate n / 2 := by
  unfold rate
  rw [pow_succ]
  ring

theorem rate_zero : Tendsto rate atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

def eps (n : ℕ) : ℝ := rate n ^ 4
lemma eps_pos (n : ℕ) : 0 < eps n := pow_pos (rate_pos _) _

/-- Spacer data. Every subcolumn has a spacer below it.
Additional top spacers make every fixed moment exact eventually. -/
structure Recipe where
  h : ℕ → ℕ
  M : ℕ → ℕ
  N : ℕ → ℕ
  npos : ∀ s, 0 < N s
  width : ∀ s, 0 < M s
  reserve : ∀ s, 2^(s+1) * (M s + (s+2)) ≤ h s
  update : ∀ s, h (s+1) = N s * (h s + M s + (s+2))
  G : ∀ s, Good (eps s) (M s) (N s)

theorem recipe_exists (hf : FiniteInput) : Nonempty Recipe := by
  choose M hm hh using fun n ↦ hf (eps n) (eps_pos n)
  let B (n : ℕ) := 2^(n+1)*(M n + (n+2))
  have H (n : ℕ) : ∃ N : ℕ, 0 < N ∧ B (n+1) ≤ N ∧ Nonempty (Good (eps n) (M n) N) :=
    ((eventually_gt_atTop 0).and ((eventually_ge_atTop (B (n+1))).and (hh n))).exists
  choose N hp hb hg using H
  let h (n : ℕ) := Nat.rec (motive := fun _ ↦ ℕ) (B 0)
    (fun k x ↦ N k * (x + M k + (k+2))) n
  refine ⟨⟨h,M,N,hp,hm,?_,fun s ↦ rfl,fun s ↦ Classical.choice (hg s)⟩⟩
  rintro (_|s)
  · exact le_rfl
  · exact (hb s).trans (Nat.le_mul_of_pos_right _ (show 0 < h s + M s + (s+2) by omega))

lemma sc_norm {N : ℕ} (hN : 0 < N) : ‖sc N‖^2 = 1/(N:ℝ) := by
  rw [sc,norm_div,norm_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    div_pow,one_pow,Real.sq_sqrt (by positivity)]

namespace Recipe

variable (R : Recipe)

def step (s : ℕ) : ℕ := R.h s + R.M s + (s+2)
def base (s : ℕ) (j : Fin (R.N s)) : ℕ :=
  1 + (j.val * R.step s + (R.G s).offset j)

theorem bottom (s : ℕ) (j : Fin (R.N s)) : 1 ≤ R.base s j := by
  unfold base
  omega

theorem height (s : ℕ) : s+2 ≤ R.h s := calc
  _ ≤ R.M s + (s+2) := Nat.le_add_left _ _
  _ ≤ 2^(s+1)*(R.M s+(s+2)) := Nat.le_mul_of_pos_left _ (by positivity)
  _ ≤ R.h s := R.reserve s

theorem hpos (s : ℕ) : 0 < R.h s := by have := R.height s; omega
theorem htwo (s : ℕ) : 2 ≤ R.h s := by have := R.height s; omega

theorem gap (s : ℕ) (j : Fin (R.N s)) :
    R.base s j + (R.h s + (s+2)) ≤ (j.val+1)*R.step s := by
  have h := (R.G s).small j
  unfold base
  rw [Nat.succ_mul]
  unfold step
  omega

theorem pad (s : ℕ) (j : Fin (R.N s)) :
    R.base s j + (R.h s + (s+2)) ≤ R.h (s+1) := by
  rw [R.update]
  exact (R.gap s j).trans (Nat.mul_le_mul_right _ j.isLt)

theorem inc (s : ℕ) : R.h s + (s+2) ≤ R.h (s+1) := by
  have := R.pad s ⟨0,R.npos s⟩
  omega

theorem mono : Monotone R.h := monotone_nat_of_le_succ (fun s ↦ by have := R.inc s; omega)

theorem spaced (s : ℕ) (i j : Fin (R.N s)) (h : i < j) :
    R.base s i + (R.h s + (s+2)) ≤ R.base s j :=
  (R.gap s i).trans ((Nat.mul_le_mul_right _ (show i.val+1 ≤ j.val from h)).trans
    (by unfold base; omega))

theorem sep (s : ℕ) (i j : Fin (R.N s)) (hne : i ≠ j) :
    R.base s i + R.h s ≤ R.base s j ∨ R.base s j + R.h s ≤ R.base s i := by
  rcases lt_or_gt_of_ne hne with h | h
  · left; have := R.spaced s i j h; omega
  · right; have := R.spaced s j i h; omega

lemma overhead (s : ℕ) :
    (R.M s : ℝ) + ((s:ℝ)+2) ≤ rate (s+1) * R.h s := by
  have hr : (2:ℝ)^(s+1) * (↑(R.M s)+((s:ℝ)+2)) ≤ R.h s := by exact_mod_cast R.reserve s
  unfold rate
  rw [div_pow,one_pow,one_div,le_inv_mul_iff₀ (by positivity)]
  exact hr

theorem coverage (s : ℕ) :
    (1-rate (s+1)) * (R.h (s+1) : ℝ) ≤ (R.N s : ℝ)*R.h s := by
  rw [R.update, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_ofNat]
  have ho := R.overhead s
  have h0 := rate_pos (s+1)
  have h : (1-rate (s+1))*((R.h s:ℝ)+R.M s+((s:ℝ)+2)) ≤ R.h s := by
    nlinarith [mul_nonneg h0.le (show (0:ℝ) ≤ (R.M s:ℝ)+(s+2) by positivity)]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left h (by positivity)

def P (s : ℕ) : Wave := sc (R.N s) • ∑ j, char (R.base s j)

def Q (s n : ℕ) : Wave := ∏ l ∈ Finset.Ico s n, R.P l

@[simp] lemma Q_refl (s : ℕ) : R.Q s s = 1 := by simp [Q]
lemma Q_next {s n : ℕ} (hs : s ≤ n) : R.Q s (n+1) = R.P n * R.Q s n := by
  rw [Q,Q,Finset.prod_Ico_succ_top hs,mul_comm]

theorem P_band (s : ℕ) :
    Band (R.h (s+1) + 1 - (R.h s + (s+2))) (R.P s) := by
  apply Band.smul
  apply Band.sum
  intro j _
  exact Band.atom _ (by have := R.pad s j; omega)

theorem Q_band {s n : ℕ} (hs : s ≤ n) : Band (R.h n + 1 - R.h s) (R.Q s n) := by
  induction n, hs using Nat.le_induction with
  | base => rw [Q_refl]; exact Band.one (by omega)
  | succ n hs ih =>
    rw [R.Q_next hs]
    have := R.inc n
    have := R.mono hs
    exact (R.P_band n).mul ih (by omega)

theorem Q_inside {s n : ℕ} (hs : s ≤ n) : Band (R.h n - 1) (R.Q s n) :=
  (R.Q_band hs).mono (by have := R.htwo s; omega)

theorem mass_P (s : ℕ) {F : Wave} (hf : Band (R.h s) F) : mass (R.P s * F) = mass F := by
  unfold P
  rw [smul_mul_assoc,Finset.sum_mul,mass_smul,sc_norm (R.npos s),
    Band.mass_disjoint _ (fun _ ↦ hf) (R.sep s)]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hn : (R.N s:ℝ) ≠ 0 := by exact_mod_cast (R.npos s).ne'
  field_simp

theorem Q_mass {s n : ℕ} (hs : s ≤ n) : mass (R.Q s n) = 1 := by
  induction n, hs using Nat.le_induction with
  | base => rw [Q_refl,mass_one]
  | succ n hs ih =>
    rw [R.Q_next hs,R.mass_P n ((R.Q_inside hs).mono (Nat.sub_le _ _)),ih]

def W (s n : ℕ) : Wave := diff * R.Q s n

@[simp] lemma W_refl (s : ℕ) : R.W s s = diff := by simp [W]

lemma W_next {s n : ℕ} (hs : s ≤ n) : R.W s (n+1) = R.P n * R.W s n := by
  rw [W,W,R.Q_next hs,mul_left_comm]

theorem W_band {s n : ℕ} (hs : s ≤ n) : Band (R.h n) (R.W s n) :=
  Band.difference.mul (R.Q_inside hs) (by have := R.htwo n; omega)

theorem W_mass {s n : ℕ} (hs : s ≤ n) : mass (R.W s n) = 2 := by
  induction n, hs using Nat.le_induction with
  | base => rw [W_refl,mass_diff]
  | succ n hs ih =>
    rw [R.W_next hs,R.mass_P n (R.W_band hs),ih]

end Recipe
end RankOne

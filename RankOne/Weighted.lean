module

public import RankOne.Recipe

/-!
# The estimate for an arbitrary earlier base

The pointwise error bound is available one column at a time. Distinct
columns occupy disjoint frequency intervals even after multiplication
by an earlier tower polynomial and by 1 − z. Orthogonality therefore
turns the sum of the column bounds into the desired integral estimate.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter
open scoped Topology ComplexConjugate InnerProductSpace

def evalPoly (M : ℕ) (u : ℕ → ℂ) : Wave := ∑ i ∈ Finset.range M, u i • char i

lemma evalPoly_band (M : ℕ) (u : ℕ → ℂ) : Band M (evalPoly M u) :=
  Band.sum fun i hi ↦ (Band.atom i (Finset.mem_range.mp hi)).smul (u i)

lemma evalPoly_eq (M : ℕ) (u : ℕ → ℂ) (x : T) : evalPoly M u x = poly M u (coord x) := by
  simp only [evalPoly,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,char_nat,poly]

namespace Recipe

variable (R : Recipe)

def approxCol (n : ℕ) (j : Fin (R.N n)) : Wave :=
  evalPoly (R.M n) ((R.G n).model j)

def residue (n : ℕ) (j : Fin (R.N n)) : Wave :=
  char ((R.G n).offset j) - R.approxCol n j

def V (n : ℕ) : Wave := char 1 * (sc (R.N n) • ∑ j, char (j.val * R.step n : ℕ) * R.approxCol n j)

lemma col_band (n : ℕ) (j : Fin (R.N n)) : Band (R.M n) (R.approxCol n j) :=
  evalPoly_band _ _

lemma residue_band (n : ℕ) (j : Fin (R.N n)) : Band (R.M n) (R.residue n j) :=
  (Band.atom _ ((R.G n).small j)).sub (R.col_band n j)

lemma V_cont (n : ℕ) : Continuous (R.V n) := by
  unfold V
  apply (char_cont _).mul
  apply Continuous.const_smul
  change Continuous (fun x : T ↦ (∑ j : Fin (R.N n), char (j.val * R.step n : ℕ) * R.approxCol n j) x)
  simp only [Finset.sum_apply]
  apply continuous_finsetSum
  intro i _
  exact (char_cont _).mul (R.col_band n i).cont

lemma V_bound (n : ℕ) (x : T) : ‖R.V n x‖ ≤ 1 + eps n := by
  have h := (R.G n).bound (coord x) (coord x ^ R.step n) (coord_norm x)
    (by rw [norm_pow,coord_norm,one_pow])
  rw [V,Pi.mul_apply,norm_mul,char_norm,one_mul]
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,Pi.mul_apply,char_nat,
    approxCol,evalPoly_eq]
  convert h using 3
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm,← pow_mul,Nat.mul_comm]

lemma residue_bound (n : ℕ) (j : Fin (R.N n)) (x : T) :
    ‖diff x * R.residue n j x‖^2 ≤ (R.G n).loss j := by
  simpa only [diff,residue,Pi.sub_apply,Pi.one_apply,char_nat,approxCol,evalPoly_eq]
    using (R.G n).error j (coord x) (coord_norm x)

lemma split {s n : ℕ} :
    R.W s n * (R.P n - R.V n) =
      char 1 * (sc (R.N n) • ∑ j : Fin (R.N n), char (j.val * R.step n : ℕ) * (R.W s n * R.residue n j)) := by
  rw [P,V,mul_smul_comm,mul_smul_comm,Finset.mul_sum,Finset.mul_sum,← smul_sub,mul_smul_comm,← Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [base,Nat.cast_add,Nat.cast_one,Nat.cast_add,char_add,char_add,residue]
  ring

lemma step_sep (n : ℕ) (i j : Fin (R.N n)) (hne : i ≠ j) :
    i.val * R.step n + R.step n ≤ j.val * R.step n ∨
    j.val * R.step n + R.step n ≤ i.val * R.step n := by
  rw [← Nat.succ_mul,← Nat.succ_mul]
  rcases lt_or_gt_of_ne hne with h | h
  · left; exact Nat.mul_le_mul_right _ h
  · right; exact Nat.mul_le_mul_right _ h

lemma step_band {s n : ℕ} (hs : s ≤ n) (j : Fin (R.N n)) :
    Band (R.step n) (R.W s n * R.residue n j) :=
  (R.W_band hs).mul (R.residue_band n j) (by unfold step; omega)

lemma column_mass {s n : ℕ} (hs : s ≤ n) (j : Fin (R.N n)) :
    mass (R.W s n * R.residue n j) ≤ (R.G n).loss j := by
  have hq := (R.Q_band hs).cont
  have hc := (R.step_band hs j).cont
  calc
    _ ≤ ∫ x, (R.G n).loss j * ‖R.Q s n x‖ ^ 2 ∂haar := by
      refine integral_mono (ck_int (hc.norm.pow 2))
        (ck_int (continuous_const.mul (hq.norm.pow 2))) ?_
      intro x
      change ‖(R.W s n * R.residue n j) x‖ ^ 2 ≤ (R.G n).loss j * ‖R.Q s n x‖ ^ 2
      rw [W,Pi.mul_apply,Pi.mul_apply,mul_right_comm,norm_mul,mul_pow]
      exact mul_le_mul_of_nonneg_right (R.residue_bound n j x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul,← mass,R.Q_mass hs,mul_one]

/-- A uniform estimate despite the possibly large height and the
supremum norm of the preceding product. -/
theorem weighted {s n : ℕ} (hs : s ≤ n) :
    mass (R.W s n * (R.P n - R.V n)) ≤ eps n := by
  rw [R.split, mass_shift, mass_smul,sc_norm (R.npos _),Band.mass_disjoint _ (R.step_band hs) (R.step_sep n)]
  have hn : 0 < (R.N n:ℝ) := by exact_mod_cast R.npos n
  rw [one_div,inv_mul_le_iff₀ hn]
  exact (Finset.sum_le_sum (fun j _ ↦ R.column_mass hs j)).trans (R.G n).mean

end Recipe
end RankOne

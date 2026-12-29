module

public import RankOne.Koopman

/-!
# Normalized bases and first differences

At stage s the normalized base is the sum of its copies in the next
tower divided by the square root of their number. This is the same
normalization used in the polynomial P s. The difference of two
consecutive normalized levels has mean zero.
-/

@[expose] public section

noncomputable section

set_option maxHeartbeats 1600000

namespace RankOne

open MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace ComplexConjugate symmDiff

namespace Recipe.Realization
variable {R : Recipe} (S : R.Realization)

def scale (s : ℕ) : ℂ := 1 / (Real.sqrt (S.width s) : ℂ)

lemma scale_ne (s : ℕ) : S.scale s ≠ 0 := by
  have hp := S.width_pos s
  exact one_div_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne')

lemma scale_mul (s : ℕ) : conj (S.scale s) * S.scale s * (S.width s:ℂ) = 1 := by
  have hp := S.width_pos s
  have h : (Real.sqrt (S.width s):ℂ)^2 = (S.width s:ℂ) := by
    rw [← Complex.ofReal_pow,Real.sq_sqrt hp.le]
  simp only [scale,map_div₀,map_one,Complex.conj_ofReal,
    ← pow_two,div_pow,h,one_pow]
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp.ne')

lemma scale_next (s : ℕ) : S.scale s = sc (R.N s) * S.scale (s+1) := by
  rw [scale,scale,sc,S.width_next,Real.sqrt_mul (by positivity),Complex.ofReal_mul,
    div_mul_div_comm,one_mul]

/-- The normalized base vector and its first difference. -/
def vec (s : ℕ) : Hilb S.μ := S.scale s • S.ledge s 0
def delta (s : ℕ) : Hilb S.μ := S.vec s - S.U 1 (S.vec s)

lemma U_vec (s : ℕ) (k : ℤ) :
    S.U k (S.vec s) = S.scale s • S.ledge s k := by
  rw [vec,map_smul,move_ledge]

lemma delta_mem (s : ℕ) : S.delta s ∈ meanZero S.μ := by
  rw [mem_zero,delta,inner_sub_right,U_mean,sub_self]

def family (s : ℕ) (k : ℤ) : meanZero S.μ :=
  ⟨S.U k (S.delta s),S.U_mem k (S.delta_mem s)⟩

lemma action_family (s : ℕ) (k l : ℤ) :
    S.action k (S.family s l) = S.family s (k+l) :=
  Subtype.ext (S.U_add k l _).symm

lemma levels_inner (s i j : ℕ) (hi : i < R.h s) (hj : j < R.h s) :
    ⟪S.U i (S.vec s),S.U j (S.vec s)⟫_ℂ =
      if i = j then 1 else 0 := by
  rw [U_vec,U_vec,inner_smul_left,inner_smul_right,ledge,ledge,ind_ind,← mul_assoc]
  split
  · next he =>
    subst j
    rw [Set.inter_self,S.level_width,S.scale_mul]
  · next he =>
    have hd : Disjoint (R.level s i) (R.level s j) :=
      R.floors_disjoint s (i:=⟨i,hi⟩) (j:=⟨j,hj⟩) (fun h ↦ he (congrArg Fin.val h))
    simp [Set.disjoint_iff_inter_eq_empty.mp hd]

lemma ledge_next (s : ℕ) :
    S.ledge s 0 = ∑ j, S.ledge (s+1) (R.base s j) := by
  let L : Fin (R.N s) → Set X := fun j ↦ R.level (s+1) (R.base s j)
  have hm (j) : MeasurableSet (L j) := R.level_meas _ _
  have hd : Pairwise (Function.onFun Disjoint L) := by
    intro i j h
    exact R.floors_disjoint (s+1) (i:=⟨_,R.base_lt s i⟩) (j:=⟨_,R.base_lt s j⟩)
      (fun e ↦ h (R.base_inj _ (congrArg Fin.val e)))
  rw [ledge,ind_congr S.μ (k:=MeasurableSet.iUnion hm) (R.level_union s)]
  exact ind_all _ hm hd _

lemma vec_next (s : ℕ) :
    S.vec s = sc (R.N s) • ∑ j, S.U (R.base s j) (S.vec (s+1)) := by
  simp only [S.U_vec,← Finset.smul_sum,smul_smul,← S.scale_next]
  rw [vec,S.ledge_next]

end Recipe.Realization
end RankOne

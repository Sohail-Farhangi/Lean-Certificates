module

public import PCoeff.LocalStationary
public import PMix.RowRay

/-! # Scaling a frequency when replacing the incoming row -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed.LocalTest

open PMix.Tree PMix.Window Real Finset
open scoped Classical
variable {ι : Type*} [Fintype ι] {P : Dictionary ι}
  {E F : ℕ → List ι → Prop}

open Matrix PMix.Wedge
open scoped Matrix
variable {k : ℕ} {A : ι → Square k} {δ : ℝ} {x y : Row k}

open PMix.SectionMap

def hat (x : Row k) := (total x)⁻¹ • x

theorem simple (hx : ∀ j, 0 ≤ x j) (ht : 0 < total x) :
    hat x ∈ simplex k := by
  exact ⟨fun j ↦ mul_nonneg (inv_pos.mpr ht).le (hx j),show total (hat x) = 1 by
    rw [hat,total_smul,inv_mul_cancel₀ ht.ne']⟩

theorem prop (M : Square k) (ht : 0 < total x) :
    ray M (hat x) = hat (x ᵥ* M) := by
  rw [ray_eq,hat,smul_vecMul,total_smul,smul_smul,_root_.mul_inv_rev,mul_assoc,
    inv_inv,mul_inv_cancel₀ ht.ne',mul_one,hat]

theorem adjust {B t : ℝ} (hx : 0 < total x) (hy : 0 < total y)
    (ht : t ∈ band B x) :
    ∃ s ∈ band B y, ‖s • y - t • x‖ ≤ dist (hat x) (hat y) := by
  let c := t * total x
  refine ⟨c / total y,?_,?_⟩
  · unfold band
    simp only [mem_ofPred_eq,abs_div,abs_of_pos hy,div_mul_cancel₀ _ hy.ne',c,
      abs_mul,abs_of_pos hx]
    exact ht
  have he : |c| ≤ 1 := by
    rw [show c = t * total x from rfl,abs_mul,abs_of_pos hx]
    exact ht.2.trans (by norm_num)
  have hh : c • hat x = t • x := by
    rw [hat,smul_smul,show c = t * total x from rfl,mul_assoc,mul_inv_cancel₀ hx.ne',mul_one]
  rw [div_eq_mul_inv,mul_smul,← hh]
  change ‖c • hat y - c • hat x‖ ≤ _
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,dist_comm,dist_eq_norm]
  exact mul_le_of_le_one_left (norm_nonneg _) he

end PMix.Fixed.LocalTest

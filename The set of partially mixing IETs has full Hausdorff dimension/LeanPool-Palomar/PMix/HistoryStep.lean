module

public import PMix.LimitLayout
public import PMix.ZipCompose

/-! # Intermediate coordinates for the actual marked paths -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}

theorem break_route (b h : ℕ) :
    U.route ω (b+h) = U.route ω b ++ U.path (segment ω b h) := by
  rw [route,route,word_add,path,List.flatMap_append,List.append_assoc]
  rfl

theorem break_width (b h : ℕ) :
    (U.stage ω b).width = multiply U.family.A (segment ω b h) *ᵥ (U.stage ω (b+h)).width := by
  apply Matrix.mulVec_injective_of_isUnit ((U.route_walk ω b).product_isUnit ℝ)
  rw [← U.path_matrix,mulVec_mulVec,← product_append,← U.break_route]
  exact ((U.stage ω b).path.width_iff.mp (U.stage ω b).cut).2.symm.trans
    ((U.stage ω (b+h)).path.width_iff.mp (U.stage ω (b+h)).cut).2

def shrinkAt (b h : ℕ) := U.scaleAt ω b / U.scaleAt ω (b+h)

variable (reg : Regular D δ U.family.initialHeight ω)
include reg

theorem step_matrix (b h : ℕ) :
    U.wAt ω b = multiply U.family.A (segment ω b h) *ᵥ
        (U.shrinkAt ω b h • U.wAt ω (b+h)) ∧
    (U.shrinkAt ω b h)⁻¹ • U.rAt ω (b+h) =
        U.rAt ω b ᵥ* multiply U.family.A (segment ω b h) := by
  have hb : 0 < U.scaleAt ω b := (reg.at_height b).pos
  have hs : 0 < U.scaleAt ω (b+h) := (reg.at_height _).pos
  constructor
  · rw [wAt,wAt,shrinkAt,smul_smul,div_mul_cancel₀ _ hs.ne',mulVec_smul,U.break_width ω b h]
  change (_ / U.scaleAt ω (b+h))⁻¹ • ((U.scaleAt ω (b+h))⁻¹ • U.roofAt ω (b+h)) =
    ((U.scaleAt ω b)⁻¹ • U.roofAt ω b) ᵥ* _
  rw [smul_smul,inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hs.ne',
    one_mul,smul_vecMul,roofAt,roofAt,height_add]

end PMix.Reversal.Atlas

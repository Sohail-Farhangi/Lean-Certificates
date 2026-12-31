module

public import PCoeff.LineageStages
public import PMix.LimitSize
public import PMix.HistoryStep
public import PMix.HistoryBounds

/-! # Renormalized widths, heights and uniform contraction -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix Set Filter
open scoped Matrix Topology

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.m) {δ : ℝ} {D : Settings U.mat}

def roofAt (b : ℕ) := height U.mat U.initialHeight ω b
def scaleAt (b : ℕ) := total (U.roofAt ω b)
def rAt (b : ℕ) := unitHeight (U.roofAt ω b)
def wAt (b : ℕ) := U.scaleAt ω b • (U.stage ω b).width
def sizeAt (b : ℕ) := U.scaleAt ω b * total (U.stage ω b).width

theorem width_tail (b : ℕ) :
    U.wAt ω b = U.sizeAt ω b • U.atWidth ω b := by
  let t := U.atWidth ω b
  let d := (mass (product ℝ (U.route ω b)) t)⁻¹
  have ht : total t = 1 := (U.normalized_tail ω b).2
  change U.scaleAt ω b • d • t = (U.scaleAt ω b * total (d • t)) • t
  rw [total_smul,ht,mul_one,smul_smul]

theorem size_mem (r : Fit D δ U.initialHeight ω) (b : ℕ) :
    U.sizeAt ω b ∈ Icc 1 δ⁻¹ := by
  have he := (U.stage ω b).le_area (U.normalized ω) (r.at_height b)
  refine ⟨(U.stage ω b).area_le (U.normalized ω) (r.at_height b),?_⟩
  rw [← one_div,le_div_iff₀ r.rich.pos]
  change U.scaleAt ω b * total (U.stage ω b).width * δ ≤ 1
  rw [mul_comm,← mul_assoc]
  exact he

end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.m) {δ : ℝ} {D : Settings U.mat}

theorem break_route (b h : ℕ) :
    U.route ω (b+h) = U.route ω b ++ U.path (segment ω b h) := by
  rw [route,route,word_add,path,List.flatMap_append,List.append_assoc]
  rfl

theorem break_width (b h : ℕ) :
    (U.stage ω b).width = multiply U.mat (segment ω b h) *ᵥ (U.stage ω (b+h)).width := by
  apply Matrix.mulVec_injective_of_isUnit ((U.route_walk ω b).product_isUnit ℝ)
  rw [← U.path_matrix,mulVec_mulVec,← product_append,← U.break_route]
  exact ((U.stage ω b).path.width_iff.mp (U.stage ω b).cut).2.symm.trans
    ((U.stage ω (b+h)).path.width_iff.mp (U.stage ω (b+h)).cut).2

def shrinkAt (b h : ℕ) := U.scaleAt ω b / U.scaleAt ω (b+h)

variable (reg : Fit D δ U.initialHeight ω)
include reg

theorem step_matrix (b h : ℕ) :
    U.wAt ω b = multiply U.mat (segment ω b h) *ᵥ
        (U.shrinkAt ω b h • U.wAt ω (b+h)) ∧
    (U.shrinkAt ω b h)⁻¹ • U.rAt ω (b+h) =
        U.rAt ω b ᵥ* multiply U.mat (segment ω b h) := by
  have hb : 0 < U.scaleAt ω b := (reg.at_height b).pos
  have hs : 0 < U.scaleAt ω (b+h) := (reg.at_height _).pos
  constructor
  · rw [wAt,wAt,shrinkAt,smul_smul,div_mul_cancel₀ _ hs.ne',mulVec_smul,U.break_width ω b h]
  change (_ / U.scaleAt ω (b+h))⁻¹ • ((U.scaleAt ω (b+h))⁻¹ • U.roofAt ω (b+h)) =
    ((U.scaleAt ω b)⁻¹ • U.roofAt ω b) ᵥ* _
  rw [smul_smul,inv_div,div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ hs.ne',
    one_mul,smul_vecMul,roofAt,roofAt,height_add]

end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.m) {δ : ℝ} {D : Settings U.mat}

theorem shrink_bounds (reg : Fit D δ U.initialHeight ω) (b h : ℕ) :
    U.shrinkAt ω b h ∈ Icc (D.B ^ h)⁻¹ ((2:ℝ)^h)⁻¹ := by
  have hb : 0 < U.scaleAt ω b := (reg.at_height b).pos
  have hs : 0 < U.scaleAt ω (b+h) := (reg.at_height _).pos
  have hg : 2^h * U.scaleAt ω b ≤ U.scaleAt ω (b+h) := by
    rw [scaleAt,scaleAt,roofAt,roofAt,height_add]
    simpa only [seg_len] using geometric_growth reg.rich (reg.at_height b) (segment ω b h)
  have ht := Stretch.words reg.rich.adm D.stretch (segment ω b h)
  rw [seg_len] at ht
  have hh : U.scaleAt ω (b+h) ≤ D.B^h * U.scaleAt ω b := by
    rw [scaleAt,scaleAt,roofAt,roofAt,height_add]
    exact ht.grows _ (reg.at_height b).nonneg
  rw [shrinkAt,mem_Icc,le_div_iff₀ hs,div_le_iff₀ hs,
    inv_mul_le_iff₀ ht.pos,le_inv_mul_iff₀ (by positivity : (0 : ℝ) < 2^h)]
  exact ⟨hh,hg⟩

end PMix.Lineage.Atlas
end

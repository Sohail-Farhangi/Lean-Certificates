module

public import PMix.LimitPredecessor

/-! # Compact set of rescaled limiting widths -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy PMix.SectionMap Matrix Set Filter
open scoped Matrix Topology

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}

def roofAt (b : ℕ) := height U.family.A U.family.initialHeight ω b
def scaleAt (b : ℕ) := total (U.roofAt ω b)
def rAt (b : ℕ) := unitHeight (U.roofAt ω b)
def wAt (b : ℕ) := U.scaleAt ω b • (U.stage ω b).width
def sizeAt (b : ℕ) := U.scaleAt ω b * total (U.stage ω b).width

theorem width_tail (b : ℕ) :
    U.wAt ω b = U.sizeAt ω b • U.tail ω b := by
  let t := U.tail ω b
  let d := (mass (product ℝ (U.route ω b)) t)⁻¹
  have ht : total t = 1 := (U.tail_norm ω b).2
  change U.scaleAt ω b • d • t = (U.scaleAt ω b * total (d • t)) • t
  rw [total_smul,ht,mul_one,smul_smul]

theorem size_mem (r : Regular D δ U.family.initialHeight ω) (b : ℕ) :
    U.sizeAt ω b ∈ Icc 1 δ⁻¹ := by
  have he := (U.stage ω b).le_area (U.family.normalized ω) (r.at_height b)
  refine ⟨(U.stage ω b).area_le (U.family.normalized ω) (r.at_height b),?_⟩
  rw [← one_div,le_div_iff₀ r.rich.pos]
  change U.scaleAt ω b * total (U.stage ω b).width * δ ≤ 1
  rw [mul_comm,← mul_assoc]
  exact he

end PMix.Reversal.Atlas

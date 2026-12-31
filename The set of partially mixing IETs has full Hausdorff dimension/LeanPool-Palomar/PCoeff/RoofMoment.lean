module

public import PCoeff.ReturnRoof

/-! # Summability on a left neighbourhood of the ambient exponent -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Return
open PMix.Rauzy Pressure Matrix Finset Real
open scoped Matrix
variable {k N n m : ℕ} {r p : Rows (Fin k)} {A J l v : List (Arrow (Fin k))}

variable (C : Cut r A J)


theorem single_inj (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) :
    Function.Injective (fun w : Block r A J 1 ↦ w 0) := by
  intro u w he
  funext i
  exact Subsingleton.elim (α:=Fin 1) 0 i ▸ he

def integrableAt (r : Rows (Fin k)) (A J : List (Arrow (Fin k))) (a : ℝ) :=
  Summable fun w : Block r A J 1 ↦ exp (-a * roof 1 w)

include C in
theorem Cut.margin :
    ∀ᶠ σ in 𝓝[>] (0:ℝ), integrableAt r A J (k-σ) := by
  have : NeZero k := C.ne
  obtain ⟨N,H⟩ := C.access
  filter_upwards [Speed.moment_gaps H C.left C.right] with σ hs
  unfold integrableAt
  simp only [roof_poslen _ Nat.one_pos,spell_one]
  exact hs.comp_injective (single_inj r A J)

end Return

end PMix.Fixed

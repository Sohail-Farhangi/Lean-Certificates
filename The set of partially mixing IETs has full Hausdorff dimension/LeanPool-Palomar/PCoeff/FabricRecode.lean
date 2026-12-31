module

public import PCoeff.FabricPhases
public import PCoeff.FabricGates
public import PMix.TileRecode

/-! # Fixed phases under the return map -/
@[expose] public section
noncomputable section

section
namespace PMix.Fixed.Fabric
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {n : ℕ} {c : ℝ}

open MeasureTheory
namespace Route
variable (C D : Sheet (n+1))


open PMix.Twist Period Filter
open scoped Classical Topology
variable {z w : Book (n+1)}


variable {g : C.Points → ℂ}

def recodePhase (c : ℝ) (z : Book (n+1)) (g : C.Points → ℂ) (p : D.Points) :=
  g (unwrap C D c p) * prephase C D c z p

variable (F : Turn C D c)
include F

omit F in
theorem recode_unit (hz : Tuned z) (hg : IsPhase g) :
    IsPhase (recodePhase C D c z g) := by
  have h := prephase_valid (c:=c) C D hz
  refine ⟨(hg.1.comp (Route.measurable)).mul h.1,?_⟩
  intro p
  rw [recodePhase,norm_mul,hg.2,h.2,one_mul]

theorem recode_fixed (h : Steers C.r D.r c z w) (hz : Tuned z)
    (hg : Hull.Fixed C.area (action C.V) (C.voice z) g) :
    Hull.Fixed D.area (action D.V) (D.voice w) (recodePhase C D c z g) := by
  intro t
  filter_upwards [(F.preserve C D).quasiMeasurePreserving.ae (hg (c⁻¹*t))] with p hp
  change C.voice z (c⁻¹*t) (unwrap C D c p) *
    g (C.V.move (c⁻¹*t) (unwrap C D c p)) = g (unwrap C D c p) at hp
  unfold unwrap at hp
  rw [← F.vertical] at hp
  change D.voice w t p * recodePhase C D c z g (D.V.move t p) = recodePhase C D c z g p
  unfold recodePhase
  rw [← hp,mul_right_comm _ (g _) (prephase C D c z p),F.phase_transfer C D h hz]
  ring

end Route
end PMix.Fixed.Fabric
end

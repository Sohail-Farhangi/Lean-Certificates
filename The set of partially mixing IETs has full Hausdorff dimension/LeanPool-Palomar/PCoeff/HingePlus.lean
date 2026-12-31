module

public import PCoeff.HingeCore
public import PCoeff.ConeBulk

/-! # Translating the interior of a suspension cone -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}


theorem plus (hx : x ∈ cone p) (hz : z ∈ cone p) : x+z ∈ cone p := by
  constructor
  · intro m
    rw [Suspend.up,position_add]
    exact add_nonneg (hx.1 m) (hz.1 m)
  intro m
  rw [dn,position_add,neg_add]
  exact add_nonneg (hx.2 m) (hz.2 m)

theorem inside_plus (hx : x ∈ interior (cone p)) (hz : z ∈ cone p) :
    x+z ∈ interior (cone p) := by
  have ho : IsOpen ((fun y ↦ y - z) ⁻¹' interior (cone p)) :=
    isOpen_interior.preimage (continuous_id.sub continuous_const)
  have hs : (fun y ↦ y - z) ⁻¹' interior (cone p) ⊆ cone p := by
    intro y hy
    simpa using plus (interior_subset (s:=cone p) (show y-z ∈ interior (cone p) from hy)) hz
  exact interior_maximal hs ho (by simpa)

def select (i w : Fin k) (z : Fin k → ℝ) (m : Fin k) :=
  if m ∈ ({i,w} : Finset (Fin k)) then z m else 0


end Hinge

end Prism
end PMix.Fixed

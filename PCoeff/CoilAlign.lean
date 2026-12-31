module

public import PCoeff.CoilNormal
public import PCoeff.LoftUnit

/-! # Cancellation along a reversed block -/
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

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}


def Aligned (X Y : List (Fin k)) (v : Fin k → ℝ) :=
  ∀ i ∈ X, position X v i = position Y v i

theorem Aligned.flip_sum (h : Aligned U U.reverse v) (hn : U.Nodup) :
    ∀ i ∈ U, position U v i + v i + position U v i = spanLen U v := by
  intro i hi
  rw [← flip hn hi v,← h i hi]

theorem Aligned.shades (h : Aligned U U.reverse v) (hn : U.Nodup) (hi : i ∈ U) :
    position U v i = 0 ∨ position U v i = spanLen U v := by
  simpa only [zero_add] using
    RankBand.Relay.Loft.Reflected.shades (t:=0) (s:=spanLen U v) (v:=v)
      hn hi (Or.inl rfl) (fun j hj ↦ by simpa only [zero_add] using h.flip_sum hn j hj)

end Coil
end Hinge
end Prism
end PMix.Fixed

module

public import PCoeff.CoilCore
public import PCoeff.MosaicWinner
public import PCoeff.LoftMirror

/-! # Prefix sums on the kernel do not change under a Rauzy step -/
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

open PMix.Fixed.RankBand.Relay PMix.Window

open PMix.Fixed.RankBand RankBand.Relay.Loft PMix.Fixed.Absolute.Frame
variable {E : Arrow (Fin k)} {H I : Matrix (Fin k) (Fin k) ℝ}


theorem keep (he : Step p E q) (hp : p.Valid)
    (hv : Suspend.height p (E.matrix ℝ *ᵥ v) = 0) (hq : Suspend.height q v = 0) (i : Fin k) :
    position p.top (E.matrix ℝ *ᵥ v) i = position q.top v i := by
  have hc (j) (hj : j ≠ E.winner) := E.mul_other v hj
  obtain ⟨s,a,b⟩ := E
  obtain ⟨_,A,B,C,_,_,ht,hb⟩ := he
  have hf := hp.2.2 i
  cases s <;> simp only [orient] at ht hb <;> subst p <;> subst q
  · exact Mosaic.head_position hp.1 hc i hf.1
  rw [← prefix_turn hv i,← prefix_turn hq i]
  exact Mosaic.head_position hp.2.1 hc i hf.2

end Coil
end Hinge
end Prism
end PMix.Fixed

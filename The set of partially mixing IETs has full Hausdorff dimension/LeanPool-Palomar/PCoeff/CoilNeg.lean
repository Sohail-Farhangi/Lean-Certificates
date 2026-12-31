module

public import PCoeff.CoilCarry

/-! # Quadratic transport is stable under negation -/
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


theorem Carried.neg (h : Carried E H I v) : Carried E H I (-v) := by
  obtain ⟨hv,hw,t,ht,he⟩ := h
  unfold Carried
  rw [mulVec_neg]
  refine ⟨grid_opp hv,grid_opp hw,t + (∑ i, v i) - ∑ i, (E.matrix ℝ *ᵥ v) i,
    (ht.add (whole_sum v (whole_coord hv))).sub (whole_sum _ (whole_coord hw)),?_⟩
  simp only [Loft.Q,Pi.neg_apply,Finset.sum_neg_distrib,Loft.B,neg_vecMul,
    neg_dotProduct,dotProduct_neg,neg_neg] at he ⊢
  linarith only [he]

end Coil
end Hinge
end Prism
end PMix.Fixed

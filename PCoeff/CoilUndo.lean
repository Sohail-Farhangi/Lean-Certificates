module

public import PCoeff.CoilNeg

/-! # If an elementary image is integral, the column is integral -/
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


theorem ungrid (he : Step p E q) (hg : Grid (E.matrix ℝ *ᵥ v)) : Grid v := by
  have hh : ∀ j, Whole (v j) := by
    intro j
    by_cases hj : j = E.winner
    · subst j
      have ha := whole_coord hg E.winner
      have hb := whole_coord hg E.loser
      rw [E.mul_winner] at ha
      rw [E.mul_other _ he.1.symm] at hb
      simpa using ha.sub hb
    rw [← E.mul_other v hj]
    exact whole_coord hg j
  unfold Whole at hh
  choose a ha using hh
  exact ⟨a,funext ha⟩

theorem kernel_after (hp : p.Valid) (he : Step p E q)
    (hv : Suspend.height p (E.matrix ℝ *ᵥ v) = 0) :
    Suspend.height q v = 0 := by
  rw [height_step (signed he hp v),hv,zero_vecMul]

end Coil
end Hinge
end Prism
end PMix.Fixed

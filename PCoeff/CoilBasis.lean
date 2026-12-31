module

public import PCoeff.CoilCarry
public import PCoeff.CoilIncident

/-! # The quadratic value on every transported basis vector -/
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


theorem unit_value (h : Split p H) (i : Fin k) : Loft.Q H (Pi.single i 1) = 1 := by
  rw [Loft.Q,Loft.B,single_vecMul,one_smul,dotProduct_single,mul_one]
  simp [Pi.single_apply,h.diag i]

theorem Carried.unit (hp : p.Valid) (he : Step p E q) (hb : Split q I) (i : Fin k) :
    Carried E (upper p) I (Pi.single i 1) := by
  have hg (j) : Grid (Pi.single j 1 : Fin k → ℝ) :=
    by rw [← Traverse.Region.vector_one]; exact vector_grid [j]
  have ha := upper_split hp
  unfold Carried
  rw [Pairs.col,Pairs.move,unit_value hb]
  refine ⟨hg i,?_,0,⟨0,by simp⟩,?_⟩
  · split
    · exact grid_plus (hg i) (hg E.winner)
    exact hg _
  rw [mul_zero,add_zero]
  split
  next hi =>
    subst i
    rw [Loft.Q,Loft.B_add]
    simp only [Pi.add_apply,Finset.sum_add_distrib,Loft.B,single_vecMul,one_smul,
      dotProduct_single,mul_one,Matrix.row,ha.diag]
    have h₀ (i : Fin k) : ∑ j, (Pi.single i (1:ℝ) : Fin k → ℝ) j = 1 := by simp [Pi.single_apply]
    rw [h₀,h₀]
    linarith only [incident_sum hp he]
  exact unit_value ha _

end Coil
end Hinge
end Prism
end PMix.Fixed

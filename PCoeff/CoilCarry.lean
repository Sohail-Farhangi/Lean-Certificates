module

public import PCoeff.CoilKeep

/-! # An integral difference of quadratic values across one arrow -/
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


def Carried (E : Arrow (Fin k)) (H I : Matrix (Fin k) (Fin k) ℝ) (v : Fin k → ℝ) :=
  Grid v ∧ Grid (E.matrix ℝ *ᵥ v) ∧
    ∃ t, Whole t ∧ Loft.Q H (E.matrix ℝ *ᵥ v) = Loft.Q I v + 2*t

theorem Carried.zero (E : Arrow (Fin k)) (H I : Matrix (Fin k) (Fin k) ℝ) :
    Carried E H I 0 := by
  have he : Grid (0 : Fin k → ℝ) := ⟨0,by ext; simp [integerRow]⟩
  unfold Carried
  rw [mulVec_zero]
  exact ⟨he,he,0,⟨0,by simp⟩,by simp [Loft.Q,Loft.B]⟩

theorem grid_plus (ha : Grid x) (hb : Grid v) : Grid (x+v) := by
  obtain ⟨a,rfl⟩ := ha
  obtain ⟨b,rfl⟩ := hb
  exact ⟨a+b,by ext; simp [integerRow]⟩

theorem grid_opp (ha : Grid x) : Grid (-x) := by
  obtain ⟨a,rfl⟩ := ha
  exact ⟨-a,by ext; simp [integerRow]⟩

theorem Carried.add (h : Carried E H I x) (h' : Carried E H I v)
    (hp : p.Valid) (he : Step p E q) (ha : Split p H) (hb : Split q I) :
    Carried E H I (x+v) := by
  obtain ⟨hx,hy,t,ht,h⟩ := h
  obtain ⟨hv,hw,u,hu,h'⟩ := h'
  have hf := hb.basic x v
  rw [height_step (signed he hp x),← dotProduct_mulVec,← ha.basic] at hf
  unfold Carried
  rw [mulVec_add]
  refine ⟨grid_plus hx hv,grid_plus hy hw,t+u+Loft.B I v x-Loft.B H (E.matrix ℝ *ᵥ v) (E.matrix ℝ *ᵥ x),
    ((ht.add hu).add (hb.whole_B hv hx)).sub (ha.whole_B hw hy),?_⟩
  simp only [Loft.Q,Pi.add_apply,Finset.sum_add_distrib,Loft.B_add] at h h' ⊢
  linarith only [h,h',hf]

end Coil
end Hinge
end Prism
end PMix.Fixed

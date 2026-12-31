module

public import PCoeff.CoilQuad
public import PCoeff.LoftStatic

/-! # A solitary chart in block form satisfies the static rank criterion -/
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


theorem Spine.matched (h : Spine p L) (hp : Axis p a b X Y) : Loft.Matched p := by
  obtain ⟨w,ht,hw⟩ := h.scale hp
  refine ⟨w,ht,upper p,upper_split hp.1,?_⟩
  intro v _ hv hu t h₀ he
  rw [hw _ hv] at hu
  obtain ⟨m,rfl⟩ := h₀
  have hh := h.quad hp.1 hv hu
  have hd := h.degree
  rcases le_total 0 (∑ i, v i) with hs|hs
  · rw [abs_of_nonneg hs] at hu
    have hm : 4 * m = (L.length:ℤ) + 1 := by
      exact_mod_cast (show 4 * (m:ℝ) = (L.length:ℝ) + 1 by linarith only [hh,he,hu])
    omega
  rw [abs_of_nonpos hs] at hu
  have hm : 4 * m = (L.length:ℤ) - 3 := by
    exact_mod_cast (show 4 * (m:ℝ) = (L.length:ℝ) - 3 by linarith only [hh,he,hu])
  omega

theorem destination (h : Axis r a b X Y) (hs : Solitary r) (hn : Y ≠ X.reverse) :
    ∃ p, Reach r p ∧ (Faithful p ∨ Loft.Matched p) := by
  obtain ⟨p,A,B,hr,hp,ht⟩ := normal h hs hn
  refine ⟨p,hr,?_⟩
  rcases ht.spine hp with he|⟨L,hL⟩
  · exact .inl he
  exact .inr (hL.matched hp)

end Coil
end Hinge
end Prism
end PMix.Fixed

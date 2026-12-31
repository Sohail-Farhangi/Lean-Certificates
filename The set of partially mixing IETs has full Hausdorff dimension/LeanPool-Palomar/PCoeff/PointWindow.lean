module

public import PCoeff.PointRemainder
public import PCoeff.PointDepth
public import PCoeff.PointWidth
public import PCoeff.PointQualify

/-! # The cover for an actual one-sided configuration -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

open Dock Return PMix.Marker Radial
variable {R : ℝ} {E J : List (Arrow (Fin k))} {H : Block p E J 1}



namespace Basin
open Cavity Plume
variable {D : ProbeSpace k} {P : Module.End ℝ (Space k)} {Q : Space k}

namespace Moor
variable {G : Set (Joint k)} {Y V₀ : Space k} {S : Finset (Fin k)} {K : ℝ}

namespace Loch
variable {I F Z H₀ : Finset (Fin k)} {b₀ B₀ : ℝ}

namespace Point
variable {B₁ B₂ : List (Fin k)}

namespace Sloped
variable (h : Sloped p i j I x z R u)
include h


theorem residual (hu : u ≤ 1) (hF : F ⊆ outer i j) (hm : small p i x z R u F) :
    |gather (outer i j \ F) z| * x i ≤ cost R * (height p z ⬝ᵥ x) := by
  have he : small p i x z R 1 (outer i j) := by simpa [small] using h.total
  have hb := mul_le_of_le_one_right (zero_le_one.trans h.unit) hu
  have hw := remainder (b:=1) hF (h.width i).le h.area.le he hm
    (by linarith only [hb,cost_big h.unit])
  simpa only [small,mul_one] using hw

theorem window (hu : u ∈ Ioc (0:ℝ) 1)
    (hp : p.Valid) (hs : ¬ Order.split p) (hc : z ∈ cone p)
    (hF : F ⊆ outer i j) (hI : I ⊆ outer i j) (he : F ≠ I)
    (hr : Prior p.top j F ∨ Prior p.bottom j F)
    (hf : small p i x z R u F) (hi : small p i x z R u I)
    (hx : Extra p i j x z (grade p i j I x z R) (cost R) u F I) :
    Window p i j x z (grade p i j I x z R) (cost R) u := by
  refine ⟨h.positive,h.width i,h.area,h.width_bound hu.1.le,h.post_bound,?_⟩
  have ht : Pattern p i j x z (grade p i j I x z R) (cost R) u F I := by
    refine ⟨hp,hs,hc,h.width i,by simp [grade,outer],by simp [grade,outer],
      fun _ hm ↦ h.depth_bound (hI hm),fun _ hm ↦ grade_one hm,hI,hF,he,hr,
      larger h.unit hu.1.le h.area.le hf,larger h.unit hu.1.le h.area.le hi,?_⟩
    rintro S (rfl|rfl)
    · exact h.residual hu.2 hF hf
    exact h.residual hu.2 hI hi
  intro G K X b a h₁ h₂
  refine ht.qualified hx ?_ h₁ h₂
  exact fun h₀ ↦ remainder h₀ (h.width i).le h.area.le hi hf
    (by linarith only [mul_le_mul_of_nonneg_right (cost_big h.unit) hu.1.le])

end Sloped
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

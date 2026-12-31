module

public import PCoeff.ReefProbes
public import PCoeff.ReefObstruction

/-! # The unrestricted-height window for the two small prefixes -/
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

open Defect.Riding.Sea.Shoal
variable {D₁ : List (Fin k)}

namespace Wharf
variable (hwf : Wharf p i j A B C D₁)
include hwf


theorem full (he : Glint p q i j C x z y v R s u)
    (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hs : FrameSize p i x z R s) (hu : u ∈ Ioc (0:ℝ) 1)
    (hp : ¬ Order.split p) (hne : (C.toFinset \ A.toFinset).Nonempty)
    (hj : |position p.top z j| * x i ≤ R*u * (height p z ⬝ᵥ x))
    (hi : |position p.bottom z i| * x i ≤ R*u * (height p z ⬝ᵥ x)) :
    Window p i j x z (grade p i j (outer i j) x z R) (cost R) u := by
  refine ⟨hh.positive,hh.width i,hh.area,hh.width_bound hu.1.le,hh.post_bound,?_⟩
  intro G K X b a hr ha
  apply (hwf.ridge hh hc hu hp hne (by rwa [small,hwf.home.sum hwf.valid.1])
    (by rwa [small,hwf.away.sum hwf.valid.2.1]) hr ha).scales
  intro hf n hn hm
  rcases hwf.full_obstruction he hh hc hs hu.1 hf n hn hm with hh|⟨S,hS,ht⟩|⟨S,hS,hZ,ht⟩
  · exact .inl hh
  · exact .inr (.inl ((hr.short _ ht).ready hS (by simp)))
  exact .inr (.inr ⟨S,hS,hZ,hr.localize _ _ ht⟩)

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

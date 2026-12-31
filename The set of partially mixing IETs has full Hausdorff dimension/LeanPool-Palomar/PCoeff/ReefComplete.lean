module

public import PCoeff.ReefProbes

/-! # A small sum excluding each of the terminal coordinates -/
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


theorem twin_complete (hp : p.Valid) (hs : ¬ Order.split p)
    (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hu : u ∈ Ioc (0:ℝ) 1) (hj : i ∈ I) (hi : i ∉ F) (hf : outer i j ⊆ F)
    (h₁ : small p i x z (cost R) u I) (h₂ : small p i x z (cost R) u F) :
    Window p i j x z (grade p i j (outer i j) x z R) (cost R) u := by
  refine ⟨hh.positive,hh.width i,hh.area,hh.width_bound hu.1.le,hh.post_bound,?_⟩
  intro G K X b a hr ha
  have ho : i ∉ outer i j := by simp [outer]
  have ht := ha.single (hr.short _ h₁) hj (grade_one ho)
  have he := chain hp hs ho hc (hh.width i).le (fun _ hm ↦ hh.depth_bound hm) hr
  refine ⟨ha.strict ht,ha.floor ht (fun _ hm ↦ grade_one hm) he,?_,?_⟩
  · intro m
    by_cases hm : m ∈ outer i j
    · exact (ha.limit (hr.short _ h₂) (hf hm)).le
    simpa [grade,hm] using ha.cut
  intro m
  by_cases hm : m ∈ outer i j
  · exact .inl (ha.bound ht.core ha.small (hr.short _ h₂) (hf hm) (by simpa using hi)).le
  exact .inr (above_one ha.cut (grade_one hm))
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

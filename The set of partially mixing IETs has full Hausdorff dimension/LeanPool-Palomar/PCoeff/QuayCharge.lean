module

public import PCoeff.WharfEnds

/-! # A single short form sensing the terminal suffices -/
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


theorem charged (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p)
    (hf : small p i x z R u A.toFinset) (hi : i ∈ S)
    (hs : small p i x z (cost R) u S) :
    Window p i j x z (grade p i j (outer i j) x z R) (cost R) u := by
  refine ⟨hh.positive,hh.width i,hh.area,hh.width_bound hu.1.le,hh.post_bound,?_⟩
  intro G K X b a hr ha
  have h₁ := hr.short _ hs
  have h₂ := hr.short _ (larger hh.unit hu.1.le hh.area.le hf)
  have ho : i ∉ outer i j := by simp [outer]
  have hz := hr.unit (outer i j) (hh.total.trans
    (mul_le_mul_of_nonneg_right (cost_self hh.unit) hh.area.le))
  have ht := ha.single h₁ hi (grade_one ho)
  have he := chain hwf.valid hp ho hc (hh.width i).le (fun _ hm ↦ hh.depth_bound hm) hr
  refine ⟨ha.strict ht,ha.floor ht (fun _ hm ↦ grade_one hm) he,?_,?_⟩
  · intro m
    by_cases hm : m ∈ outer i j
    · exact (ha.capped ht.core hz hm (by simpa using ho)).le
    simpa [grade,hm] using ha.cut
  intro m
  by_cases hm : m ∈ outer i j
  · by_cases hm' : m ∈ A.toFinset
    · exact .inl (ha.bound ht.core ha.small h₂ hm' (by
        simpa using show i ∉ A.toFinset from fun h ↦ ho (hwf.left.1 h))).le
    have hb : m ∈ B := List.mem_toFinset.mp (by
      rw [hwf.left.2.1]; exact Finset.mem_sdiff.mpr ⟨hm,hm'⟩)
    obtain ⟨F,hF,hj,hi'⟩ := hwf.witness (List.mem_append_left [i] hb)
    have hv := hr.localize m F ((mul_le_mul_of_nonneg_right
      (flag hwf.valid hc (.inl hF)) (hh.width i).le).trans (hh.depth_bound hm))
    exact .inr ((grade_one (by simp [outer] : j ∉ outer i j)).trans
      (ha.bound ht.core (ha.pos m) hv hj (by simpa using hi')).le)
  exact .inr (above_one ha.cut (grade_one hm))

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

module

public import PCoeff.ReefScales
public import PCoeff.QuayLong

/-! # The two rows give a full family of independent prefix probes -/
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


theorem ridge (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p)
    (hne : (C.toFinset \ A.toFinset).Nonempty)
    (hF : small p i x z R u A.toFinset) (hI : small p i x z R u C.toFinset)
    (hr : Readout p i x z (grade p i j (outer i j) x z R) (cost R) u G K)
    (ha : Price p i G X (grade p i j (outer i j) x z R) K b a u) :
    Ridge p i G X (grade p i j (outer i j) x z R) K b a u i j A.toFinset C.toFinset := by
  have hz := hr.unit _ (hh.residual hu.2 hwf.right.1 hI)
  have he := chain hwf.valid hp (I:=outer i j) (i:=i) (by simp [outer]) hc (hh.width i).le
    (fun _ hm ↦ hh.depth_bound hm) hr
  refine ⟨ha,hwf.different.symm,by simp [grade,outer],by simp [grade,outer],
    hwf.left.1,hwf.right.1,hne,hr.short _ (larger hh.unit hu.1.le hh.area.le hF),
    hr.short _ (larger hh.unit hu.1.le hh.area.le hI),hz,he,?_,?_⟩
  · intro m hm
    have hb : m ∈ B := List.mem_toFinset.mp (by rwa [hwf.left.2.1])
    obtain ⟨S,hS,hj,hi⟩ := hwf.witness (List.mem_append_left [i] hb)
    exact ⟨S,hj,hi,hr.localize m S ((mul_le_mul_of_nonneg_right
      (flag hwf.valid hc (.inl hS)) (hh.width i).le).trans
        (hh.depth_bound (Finset.mem_sdiff.mp hm).1))⟩
  intro m hm
  have hb : m ∈ D₁ := List.mem_toFinset.mp (by rwa [hwf.right.2.1])
  obtain ⟨S,hS,hi,_⟩ := hwf.reverse.witness (List.mem_append_left [j] hb)
  exact (hr.localize m S ((mul_le_mul_of_nonneg_right
    (flag hwf.valid hc (.inr hS)) (hh.width i).le).trans
      (hh.depth_bound (Finset.mem_sdiff.mp hm).1))).ready hi (by simp)

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

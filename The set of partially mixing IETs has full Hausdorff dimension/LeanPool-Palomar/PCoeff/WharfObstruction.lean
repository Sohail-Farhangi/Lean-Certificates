module

public import PCoeff.WharfRead
public import PCoeff.WharfTest
public import PCoeff.WharfWide

/-! # The two-scale extra condition from a horizontal comparison -/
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


theorem obstruction (he : Echo p i j C.toFinset x z y v R s u)
    (hh : Sloped p i j C.toFinset x z R u) (hc : z ∈ cone p)
    (hs : FrameSize p i x z R s) (hu : 0 < u) :
    Extra p i j x z (grade p i j C.toFinset x z R) (cost R) u A.toFinset C.toFinset := by
  intro _ n hn hmax
  refine or_iff_not_imp_left.mpr fun hl ↦ ?_
  rcases le_or_gt (2*spanLen B x) |s| with ht|ht
  · rcases hwf.test he hh hs hu hn hmax (lt_of_not_ge hl) ht with ⟨m,hm,hv⟩|⟨Z,hZ,hZ',hv⟩
    · obtain ⟨S,hj,hg⟩ := hwf.read_back hm he.same'
      rw [← hg] at hv
      exact .inl ⟨S,hj,hs.charge (zero_le_one.trans hh.unit) hu hv⟩
    have ho : Z ⊆ outer i j \ C.toFinset := by
      intro m hm
      obtain ⟨hB,hC⟩ := Finset.mem_sdiff.mp (hZ hm)
      exact Finset.mem_sdiff.mpr ⟨(hwf.gap (List.mem_toFinset.mp hB)).1,hC⟩
    have hs' : gather Z z = ∑ m ∈ Z, v m := by
      rw [gather_at]
      exact Finset.sum_congr rfl fun m hm ↦ (he.same' m
        (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp (ho hm)).1).2).1).symm
    exact .inr ⟨Z,ho,hZ',hs.extra hh (hwf.right.1 (Finset.mem_sdiff.mp hn).1)
      (hs'.symm ▸ hv)⟩
  obtain ⟨m,hm,hw⟩ := from_gap i hwf.left.2.2.1 hs.nonzero ht
  obtain ⟨S,hj,hg⟩ := hwf.read_back (v:=z) (List.mem_append_left [i] hm) (fun _ _ ↦ rfl)
  refine .inl ⟨S,hj,?_⟩
  rw [small,hg]
  exact wide_letter hh hs hc hu.le (hwf.gap hm).1 hw

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

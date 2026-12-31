module

public import PCoeff.ReefLow

/-! # Horizontal test without a lower cutoff on any exterior scale -/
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

theorem full_test (he : Glint p q i j C x z y v R s u)
    (hh : Sloped p i j (outer i j) x z R u)
    (hs : FrameSize p i x z R s) (hu : 0 < u)
    (hn : n ∈ C.toFinset \ A.toFinset)
    (hmax : ∀ m ∈ C.toFinset \ A.toFinset,
      grade p i j (outer i j) x z R m ≤ grade p i j (outer i j) x z R n)
    (hc : grade p i j (outer i j) x z R n < 1)
    (ht : 2*spanLen B x ≤ |s|) :
    (∃ m ∈ B++[i], |position p.top v m| ≤ 4*u/|s|) ∨
      ∃ S ⊆ B.toFinset \ C.toFinset, S.Nonempty ∧
        |∑ m ∈ S, v m| ≤ 2*height p z n+k*height p z n := by
  have hd := hs.nonzero
  have hY : spanLen B y = spanLen B x := by
    unfold spanLen
    exact congrArg List.sum (List.map_congr_left fun m hm ↦ he.same m
      (Finset.mem_erase.mp (Finset.mem_erase.mp (hwf.gap hm).1).2).1)
  have he' := hwf.right.1 (Finset.mem_sdiff.mp hn).1
  obtain ⟨W,hW⟩ := he.bot
  rw [← he.top]
  refine Gully.alternatives he.valid he.probe he.cone (he.top.trans hwf.top)
    hW hwf.right.2.2.2.1 hwf.right.2.2.2.2
    (grade_lt hs he' hh.area hc (hh.tall n).le he.tall')
    (grade_lt hs he' hh.area hc (hh.tall n).le he.tall)
    ?_ he.last he.first ⟨n,hwf.within hn,(Finset.mem_sdiff.mp hn).1⟩
    (hh.tall n).le (by positivity) (fun _ hm hm' ↦ by rw [he.top]; exact hwf.full_small_column he hh hn hmax hm hm') ?_
  · rw [hY]
    exact ⟨spanLen_nonneg B hh.width,by linarith⟩
  rw [hY,← mul_div_assoc,lt_div_iff₀ hd]
  linarith only [mul_le_mul_of_nonneg_right ht hu.le,mul_pos hu hd]



end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

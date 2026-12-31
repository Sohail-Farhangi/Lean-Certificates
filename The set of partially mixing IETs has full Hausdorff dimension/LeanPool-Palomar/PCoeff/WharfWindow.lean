module

public import PCoeff.WharfObstruction

/-! # A full one-sided terminal window from a comparison -/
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


theorem distinct (hs : ¬ Order.split p) (ha : A ≠ [] ∨ C ≠ []) :
    A.toFinset ≠ C.toFinset := by
  intro he
  have hn : A.Nodup := by
    have hh := hwf.valid.1
    rw [hwf.top] at hh
    exact (List.nodup_append'.mp (List.nodup_append'.mp hh).1).1
  have hn' : C.Nodup := by
    have hh := hwf.valid.2.1
    rw [hwf.bot] at hh
    exact (List.nodup_append'.mp (List.nodup_append'.mp hh).1).1
  have hh := (List.perm_ext_iff_of_nodup hn hn').mpr
    (fun m ↦ by rw [← List.mem_toFinset,← List.mem_toFinset (l:=C),he])
  refine hs ⟨A,C,j::(B++[i]),i::(D₁++[j]),by simp [hwf.top],by simp [hwf.bot],
    ?_,by simp,by simp,hh⟩
  rintro rfl
  simp at ha
  exact ha (List.length_eq_zero_iff.mp hh.length_eq.symm)

theorem window (he : Echo p i j C.toFinset x z y v R s u)
    (hh : Sloped p i j C.toFinset x z R u) (hc : z ∈ cone p)
    (hs : FrameSize p i x z R s) (hu : u ∈ Ioc (0:ℝ) 1)
    (hp : ¬ Order.split p) (ha : A ≠ [] ∨ C ≠ [])
    (hj : |position p.top z j| * x i ≤ R*u * (height p z ⬝ᵥ x))
    (hi : |position p.bottom z i| * x i ≤ R*u * (height p z ⬝ᵥ x)) :
    Window p i j x z (grade p i j C.toFinset x z R) (cost R) u := by
  refine hh.window hu hwf.valid hp hc hwf.left.1 hwf.right.1 (hwf.distinct hp ha)
    (.inl hwf.home) ?_ ?_ (hwf.obstruction he hh hc hs hu.1)
  · rwa [small,hwf.home.sum hwf.valid.1]
  rwa [small,hwf.away.sum hwf.valid.2.1]

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

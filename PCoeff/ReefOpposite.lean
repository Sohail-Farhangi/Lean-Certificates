module

public import PCoeff.ReefComplete

/-! # The small terminal-prefix case -/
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


theorem opposite (hh : Sloped p i j (outer i j) x z R u) (hc : z ∈ cone p)
    (hu : u ∈ Ioc (0:ℝ) 1) (hp : ¬ Order.split p)
    (ht : |position p.top z i| * x i ≤ R*u * (height p z ⬝ᵥ x))
    (hb : |position p.bottom z j| * x i ≤ R*u * (height p z ⬝ᵥ x)) :
    Window p i j x z (grade p i j (outer i j) x z R) (cost R) u := by
  have ha : Prior p.top i (A++j::B).toFinset := ⟨_,[],hwf.top,rfl⟩
  have hd : Prior p.bottom j (C++i::D₁).toFinset := ⟨_,[],hwf.bot,rfl⟩
  have hn : i ∉ A++j::B := by
    have he := hwf.valid.1
    rw [hwf.top] at he
    exact fun h ↦ he.disjoint h (by simp)
  refine twin_complete hwf.valid hp hh hc hu
    (by simp : i ∈ (C++i::D₁).toFinset)
    (by simpa only [List.mem_toFinset] using hn : i ∉ (A++j::B).toFinset) ?_
    (larger hh.unit hu.1.le hh.area.le (by rwa [small,hd.sum hwf.valid.2.1]))
    (larger hh.unit hu.1.le hh.area.le (by rwa [small,ha.sum hwf.valid.1]))
  intro m hm
  have h₁ := (hwf.valid.2.2 m).1
  rw [hwf.top,List.mem_append,List.mem_singleton] at h₁
  exact List.mem_toFinset.mpr (h₁.resolve_right (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1)

end Wharf
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

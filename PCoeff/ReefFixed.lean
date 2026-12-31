module

public import PCoeff.ReefFull

/-! # The comparison can be taken at the original chart when both heights are large -/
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


theorem fixed_glint (hwf : Wharf p i j A B C D₁) (hc : z ∈ cone p)
    (he : Gully.Check p x z s u)
    (hi : |s| ≤ x i) (hj : |s| ≤ x j)
    (hh : 2 ≤ R * (height p z i * |s|)) (hh' : 2 ≤ R * (height p z j * |s|)) :
    Glint p p i j C x z x z R s u :=
  ⟨hwf.valid,rfl,⟨i::(D₁++[j]),by simp [hwf.bot]⟩,he,hc,hi,hj,hh,hh',
    fun _ _ ↦ rfl,fun _ _ ↦ rfl,fun _ _ ↦ rfl⟩

theorem wharf_of_ends (hp : p.Valid) (hi : Terminal p.top i) (hj : Terminal p.bottom j)
    (hn : i ≠ j) : ∃ A B C D₁, Wharf p i j A B C D₁ := by
  obtain ⟨U,hU⟩ := hi
  obtain ⟨V,hV⟩ := hj
  have h₁ := (hp.2.2 j).1
  have h₂ := (hp.2.2 i).2
  rw [hU,List.mem_append,List.mem_singleton] at h₁
  rw [hV,List.mem_append,List.mem_singleton] at h₂
  obtain ⟨A,B,rfl⟩ := List.append_of_mem (h₁.resolve_right hn.symm)
  obtain ⟨C,D₁,rfl⟩ := List.append_of_mem (h₂.resolve_right hn)
  exact ⟨A,B,C,D₁,hp,hn,hU,hV⟩
end Point

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

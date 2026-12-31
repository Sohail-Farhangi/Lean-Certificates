module

public import PCoeff.FlintRestrict

/-! # Covering the entire observed set by visits and pinned returns -/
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
open Mosaic PMix.Fixed.Prism.Hinge.Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

open Dock Return PMix.Marker
variable {δ : ℝ} {Y₀ : ℝ → Set (Joint k)}

open Shape
variable {β : Bool} {Q : ℝ}

namespace Gate
open Sector Traverse.Twins
variable {E J : List (Arrow (Fin k))}

open Defect Peak PMix.Window
variable {π : Equiv.Perm (Fin k)} {T : Shining π} {g : ℝ}


open Peak.Channeled.Spot Peak.Channeled

variable {H : Block T.row T.L T.R 1} {f b' : Fin k → ℝ}


theorem hit_residue (hk : 4 ≤ k) (ht : Peak.Symmetric T) (hr : Solitary T.row)
    (hu : Gently T.toChanneled u) (hh : Readied T.toChanneled a u)
    (hb : ∀ s t : ℝ, |s| * t < a → Peak.Channeled.Spot.bill T.toChanneled s t u <
      (1/2)*(Speed.length T.L)⁻¹) (ha : a ∈ Ioc (0:ℝ) (1/2)) :
    observed (test T.row T.L T.R) u ≤ᵐ[pairedLaw T.row T.L T.R]
      visitors T.row T.L T.R u ∪ residue T a u := by
  filter_upwards [law_separated T.cut T.standard,RankBand.law_independent T.cut]
  rintro ⟨y,z⟩ h₀ h₁ ⟨hz,H,x,hx,hy,hh'⟩
  change widthMap H x = y at hy
  subst y
  obtain ⟨f,hf⟩ := mem_test.mp hh'
  have he : Entrance T (widthMap H x) z :=
    ⟨(width_apply T.cut H hx).1,inlet_source hz,h₀,h₁⟩
  by_cases hm : (widthMap H x,z) ∈ visitors T.row T.L T.R u
  · exact .inl hm
  exact .inr ⟨hz,H,x,hx,rfl,f,hf,not_lt.mp (fun h ↦ hm (admit_small hk ht hr hu hb hx he hf h)),
    pin hk ht hr hu hh hb ha hx he hf hm⟩

end Gate

end Strand

end Hinge

end Prism
end PMix.Fixed

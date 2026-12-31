module

public import PCoeff.GlowRoom

/-! # Separation from accidental coincidences on every generic ray -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q : Rows (Fin k)} {i j o w : Fin k}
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

open Dusk
variable {D b₁ : ℝ}

open Plume
variable {P : Plan k} {η K : ℝ} {F : ℝ → Set (Joint k)}


namespace Glow
variable {N₀ : ℕ}


theorem tiny (a : ℝ) :
    Tendsto (fun u ↦ width u*a/u) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  refine (tendsto_const_nhds (x:=a) |>.div_atTop size_top).congr' ?_
  filter_upwards [unit_small] with u hu
  unfold width
  have := hu.1.ne'
  field_simp

theorem separated (r : Ray K η) (P : Plan k) (p : Rows (Fin k)) :
    ∀ᵐ x ∂volume, ∀ᶠ u in 𝓝[>] (0:ℝ),
      Uncrowded p (edgeX P K η x u) (width u * edgeX P K η x u P.win) := by
  have hh : ∀ᵐ x ∂volume, ∀ i j, ∀ᶠ u in 𝓝[>] (0:ℝ),
      (∃ y, diff p .top i j y ≠ 0) →
        k*(width u * edgeX P K η x u P.win) < |diff p .top i j (edgeX P K η x u)| := by
    refine ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ ?_
    by_cases hd : ∃ y, diff p .top i j y ≠ 0
    · filter_upwards [r.distances P _ hd] with x hx
      apply (hx (fun u ↦ k*(width u * edgeX P K η x u P.win)) ?_).mono
      · exact fun _ h _ ↦ h
      simpa only [x_win,mul_div_assoc,mul_zero] using (tiny (2*x P.win)).const_mul (k:ℝ)
    exact Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ h ↦ (hd h).elim
  filter_upwards [hh] with x hx
  exact eventually_all.mpr fun i ↦ eventually_all.mpr (hx i)

end Glow
end Gate
end Strand
end Hinge
end Prism
end PMix.Fixed

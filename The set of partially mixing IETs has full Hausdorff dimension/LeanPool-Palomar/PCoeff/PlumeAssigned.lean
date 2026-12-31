module

public import PCoeff.PlumeTrim
public import PCoeff.PlumeFlag

/-! # Embedding a normalized point in every assigned panel -/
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

variable {R : ℝ}

variable {S : Finset (Fin k)}

open Radial
variable {α : Type*} {F₀ : Filter α} {b₀ u₀ : α → ℝ}

namespace Plume
open Cavity
variable {D : ProbeSpace k}

variable {f g : Fin k → ℕ} {N₀ : ℕ}

variable {P : Plan k}

theorem Plan.Trim.assigned (h : P.Trim p t x z) (ht : 0 < t)
    (hf : ∀ m, Band (x m) (f m)) (hg : ∀ m, Band (z m) (g m))
    (he : N₀ = 0 ∨ ∃ m, k*N₀ < max (f m) (g m)) :
    (x,z) ∈ P.panel p t f g ∧ P.fits f g N₀ ∧ g P.pivot = 0 := by
  have hx (m) : |x m| ≤ radius f g m := by
    apply (hg m).both (hf m)
    rw [mul_comm]
    exact (h.pair m).imp_left And.symm
  have hw := (hf _).zero h.win.1
  have hm := (hf _).zero h.main.1
  have hr (l) (hl : l ∈ P.rare) := (hf l).zero (h.rare l hl).2
  have hc (l) (hl : 0 < f l) : g l = 0 :=
    (hf l).disjoint (hg l) ((h.pair l).resolve_left fun he' ↦ hl.ne' ((hf l).zero he'.1)) hl
  refine ⟨⟨⟨chest_in.mpr hx,fun m hv ↦ (h.rare m hv).1.trans (hx m)⟩,
    chest_in.mpr (fun m ↦ (hf m).both (hg m) (h.pair m)),h.sum,?_⟩,
    ⟨hw,(hg _).zero h.win.2,hm,(hg _).zero h.main.2,hr,hc,he⟩,(hg _).zero h.pivot⟩
  intro m hv
  have hl : m ∈ P.rest := by
    rw [Plan.rest,Finset.mem_sdiff,P.outer_at]
    exact ⟨⟨by rintro rfl; omega,by rintro rfl; omega⟩,fun hh ↦ hv.ne' (hr m hh)⟩
  rw [radius,hc m hv]
  exact ⟨flag_cap (hf m) ht (h.flags m hl).1 hv,flag_cap (hf m) ht (h.flags m hl).2 hv⟩

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed

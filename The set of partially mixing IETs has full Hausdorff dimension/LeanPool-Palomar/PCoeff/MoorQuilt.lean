module

public import PCoeff.MoorCharge
public import PCoeff.MoorLevels

/-! # Total normalized volume for one choice of probes -/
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

variable {N : ℕ} {L : Tags k N}

namespace Screen
variable {B₀ : Screen k}


def quilt (B₀ : Screen k) (p q : Rows (Fin k)) (E J : List (Arrow (Fin k)))
    (A : List (Fin k)) (R u : ℝ) :=
  ⋃ N, ⋃ L : Tags k N, reached p q E J (B₀.cell q A R u L)

theorem bound (B₀ : Screen k) (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (hR : 0 < R) (hu : 0 < u) (hn : o ∈ A) :
    Small p E J (B₀.quilt p q E J A R u) (series k * ((8*(8*R)^2)^k * u^(k-1))) := by
  apply small_levels _ (by positivity)
  intro N L
  by_cases h : (reached p q E J (B₀.cell q A R u L)).Nonempty
  · obtain ⟨a,ha⟩ := h
    obtain ⟨d,_,he⟩ := mem_iUnion.mp ha
    obtain ⟨S,hS⟩ := B₀.charge hR hu hn (L:=L) (q:=q) ⟨_,he⟩
    apply hS.small C hs hc hq
    · intro m
      exact div_nonneg (size_nn _ (by positivity) hu.le m) (gauge_pos L m).le
    rintro x z ⟨v,hg,hv⟩
    exact hv.across hg
  simp [Small,not_nonempty_iff_eq_empty.mp h]

end Screen

end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

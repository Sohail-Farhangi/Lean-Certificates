module

public import PCoeff.LochAcross
public import PCoeff.LochShare
public import PCoeff.LochSaving
public import PCoeff.MoorLevels

/-! # Volume of a marked two-scale cell -/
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

variable {N : ℕ} {L : Tags k N}

variable {r₀ : Record k}


theorem initial (hij : i ≠ j) (hR : 0 < R) (hu : 0 < u)
    (hh : ∀ m, 0 < Q m) (hg : Graded L (scaled r₀.1 u Q)) :
    Billed p i (cell p i j R u r₀ L) (widths i j (64*R) u Q)
      (depth (64*R) Q) ∅ (start k (64*R) u) := by
  refine ⟨_,fun m ↦ mul_pos (by positivity : 0 < 64*R) (hh m),fun _ _ ↦ rfl,
    fits_id ?_,(start_cost hij hh (64*R) u).le⟩
  rintro x z ⟨v,hv,_,hg'⟩ m
  exact up hR hu hg hg' hv m

theorem marked_cell (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (hR : 0 < R) (hu : 0 < u) (hu' : u ≤ 1) (hij : i ≠ j) :
    Small p E J (reached p q E J (cell q i j R u r₀ L))
      ((1/2:ℝ)^N * ((8*(64*R)^2)^k * u^(k-1))) := by
  by_cases he : (reached p q E J (cell q i j R u r₀ L)).Nonempty
  · obtain ⟨a,ha⟩ := he
    obtain ⟨d,_,Q,hv,hr,hg⟩ := mem_iUnion.mp ha
    have h₁ := share hR hu hr hg j
    have h₂ := initial (p:=q) hij hR hu hv.pos hg
    have hk := count hij i
    rw [Finset.card_singleton] at hk
    rw [show k-1 = k-2+1 by omega,pow_succ u,← mul_assoc ((8*(64*R)^2)^k)]
    obtain ⟨S,hS⟩ := saving (L:=L) hv.test h₁ (by positivity) hu hu' hv.pos (start_nn k _ hu.le)
      h₂ (by simpa only [← hr,snapshot] using hg)
    apply hS.small C hs hc hq
    · intro m
      exact div_nonneg (size_nn _ (by positivity) hu.le m) (hv.pos m).le
    rintro x z ⟨v,hv',_,hg'⟩
    exact across hR hu hg hg' hv' hv.pos
  simp [Small,not_nonempty_iff_eq_empty.mp he]

end Loch


end Moor

end Basin

end Strand

end Hinge

end Prism
end PMix.Fixed

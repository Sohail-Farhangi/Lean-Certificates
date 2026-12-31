module

public import PCoeff.FogDock
public import PCoeff.FogEvent

/-! # Visits to arbitrary charts with all widths comparable to a successful pole -/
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


def spray (p q : Rows (Fin k)) (E J : List (Arrow (Fin k))) (w : Fin k) (R u : ℝ) :=
  ⋃ D : Port p E J q, D.event (bounded q w R u)

theorem spray_bound (C : Cut p E J) (hs : Standard p) (hc : Clean (E++J))
    (hq : Reach p q) (hk : 3 ≤ k) (hr : 0 < R) (w : Fin k)
    (hz : ∀ i, 0 < height p z i) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u ∈ Ioc (0:ℝ) 1,
      normalizer p E J * pairedLaw p E J (spray p q E J w R u) ≤
        ENNReal.ofReal (K*u^(k-1)) := by
  obtain ⟨l,h⟩ := hq
  obtain ⟨v,hv⟩ := hs.interior_point
  have ho : (interior (cone q)).Nonempty := ⟨_,undo_inside h hs.1 hv⟩
  have hh (i) : 0 < height q (undo l z) i := by
    rw [undo_height h hs.1]
    exact (hz i).trans_le (Traverse.Bank.increase l _ hz i)
  obtain ⟨K,hK,hh'⟩ := patch_bound hk (h.valid hs.1) ho hh
    (show 0 ≤ 2*R^2 by positivity)
  refine ⟨K,hK,?_⟩
  intro u hu
  refine le_trans ?_ ((measure_mono (dock_patch (p:=q) (by omega) hr hu.1.le w)).trans
    (hh' _ _ (by positivity) hu))
  rw [kac C hs hc ⟨l,h⟩ (bounded_event ..) (read_gauge ..)]
  exact mul_le_mul_of_nonneg_left (measure_iUnion_le _) bot_le

end Strand

end Hinge

end Prism
end PMix.Fixed

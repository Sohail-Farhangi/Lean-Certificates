module

public import PCoeff.PlumeMeas
public import PCoeff.PlumeBound

/-! # Summable upper bound for unbounded normalized regions -/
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

def ceiling (k : ℕ) := ∑' n, Cavity.cost k n

theorem ceiling_nn (k : ℕ) : 0 ≤ ceiling k :=
  by unfold ceiling; exact tsum_nonneg fun _ ↦ by unfold Cavity.cost; positivity

theorem full_bound (P : Plan k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (ht : 0 < t) (hu : t ≤ 1) :
    volume (fitsChart P p t) ≤ ENNReal.ofReal (ceiling k) := by
  have he : fitsChart P p t = ⋃ n, fitsChart P p t ∩ bins k n := by
    rw [← inter_iUnion,bins_cover P.win,inter_univ]
  rw [he]
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
    (bins_bound P hp ho ht hu)).trans_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by unfold Cavity.cost; positivity) (converges k)]
  rfl

end Plume

end Strand

end Hinge

end Prism
end PMix.Fixed

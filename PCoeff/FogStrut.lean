module

public import PCoeff.FogBound
public import PCoeff.FogFocus

/-! # Covers for every pair of distinguished flag positions -/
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


variable {T : ℝ}

def strut (p : Rows (Fin k)) (i j : Fin k) (T d : ℝ) :=
  {z | RowControl p.top z T d i ∧ RowControl p.bottom z T d j}

theorem tube_of (ha : RowControl A z T d i) (hb : RowControl B z T d j) (hd : 0 ≤ d) :
    z ∈ tube (gaugeRows A B i j) T d := by
  refine ⟨ha.1,?_⟩
  change ‖(omitFlag A i z,omitFlag B j z)‖ ≤ d
  rw [Prod.norm_def]
  exact max_le (controlled A i hd ha) (controlled B j hd hb)

theorem strut_bound (hk : 3 ≤ k) (hp : p.Valid) (ho : (interior (cone p)).Nonempty)
    (hz : ∀ m, 0 < height p z m) (i j : Fin k) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ d T : ℝ, 0 < d → d ≤ T →
      volume (strut p i j T d) ≤ ENNReal.ofReal (K*T*d^(k-1)) := by
  rcases detect hk hp ho hz i j with ht|hb
  · obtain ⟨K,hK,h⟩ := tube_bound (by omega) (gauge_inj ht i)
    exact ⟨K,hK,fun d T hd hT ↦ le_trans
      (measure_mono fun z (h : z ∈ strut p i j T d) ↦ tube_of h.1 h.2 hd.le) (h d T hd hT)⟩
  obtain ⟨K,hK,h⟩ := tube_bound (by omega) (gauge_inj hb j)
  exact ⟨K,hK,fun d T hd hT ↦ le_trans
    (measure_mono fun z (h : z ∈ strut p i j T d) ↦ tube_of h.2 h.1 hd.le) (h d T hd hT)⟩

end Strand

end Hinge

end Prism
end PMix.Fixed

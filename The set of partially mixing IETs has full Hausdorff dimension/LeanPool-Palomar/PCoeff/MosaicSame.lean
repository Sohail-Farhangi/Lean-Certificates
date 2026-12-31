module

public import PCoeff.MosaicScanPath

/-! # Marks agree on all matching paths -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)} {l : List (Arrow (Fin k))}
  {x y z v τ : Fin k → ℝ} {a b t s d c : ℝ} {i j w : Fin k}
  {A B U V L : List (Fin k)} {m n : ℕ}

variable {G F : Set ℝ}

variable {o : Fin k}

variable {u : List (Fin k)} {f g : ℝ → ℝ} {C : ℝ}


theorem same_visits (h : Rail p w) {U : List (Fin k)}
    (hu : height p (vector u - v) = 0) (hU : height p (vector U - v) = 0) :
    visits w u = visits w U := by
  have he : cost (height p (atom w)) u = cost (height p (atom w)) U :=
    (roof_eq h.ok hu _).trans (roof_eq h.ok hU _).symm
  rw [visits_cost h,visits_cost h,neg_inj] at he
  exact_mod_cast he

theorem same_scan (h : Rail p w) (hx : ∀ i, 0 < x i)
    (hd : 0 < period p w x) (hz : height p τ w = 0)
    (hu : height p (vector u - v) = 0) (ht : t + max s 0 ∈ good p x v s) :
    scan p w x (height p τ) (visits w u) t = cost (height p τ) u := by
  obtain ⟨U,_,hf,hU⟩ := ht.2.2
  rw [Edge.first,add_sub_cancel_right] at hf
  rw [same_visits h hu hU,scan_path h hx hd hz hf,cost,cost,roof_eq h.ok hU,roof_eq h.ok hu]

end Mosaic

end PMix.Fixed

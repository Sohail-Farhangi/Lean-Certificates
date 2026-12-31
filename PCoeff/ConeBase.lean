module

public import PCoeff.InverseBounds
public import PCoeff.SignedOrder

/-! # The normalized full-dimensional suspension chart -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Suspend
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {A J : List (Arrow (Fin k))}


def baseSet (p : Rows (Fin k)) := {x ∈ cone p | total p x = 1}
def unitVec (p : Rows (Fin k)) (x : Fin k → ℝ) := (total p x)⁻¹ • x
def act (p : Rows (Fin k)) (l : List (Arrow (Fin k))) (x : Fin k → ℝ) :=
  unitVec p (undo l x)

theorem cone_smul (hx : x ∈ cone p) (ht : 0 ≤ t) : t • x ∈ cone p := by
  constructor
  · intro i
    rw [up,position_smul]
    exact mul_nonneg ht (hx.1 i)
  intro i
  rw [dn,position_smul,← mul_neg]
  exact mul_nonneg ht (hx.2 i)

theorem past_smul (hx : x ∈ past p l) (ht : 0 < t) : t • x ∈ past p l := by
  change product ℝ l *ᵥ (t • x) ∈ interior (cone p)
  rw [mulVec_smul]
  have ho : IsOpen ((fun u : Fin k → ℝ ↦ t⁻¹ • u) ⁻¹' interior (cone p)) :=
    isOpen_interior.preimage (by fun_prop)
  have hi : (fun u : Fin k → ℝ ↦ t⁻¹ • u) ⁻¹' interior (cone p) ⊆ cone p := by
    intro z hz
    have hu := cone_smul (interior_subset (s:=cone p) hz) ht.le
    rwa [smul_inv_smul₀ ht.ne'] at hu
  apply interior_maximal hi ho
  rw [Set.mem_preimage,inv_smul_smul₀ ht.ne']
  exact hx

theorem total_positive (h : Standard p) (hx : x ∈ cone p) (hne : x ≠ 0) :
    0 < total p x := (norm_pos_iff.mpr hne).trans_le (h.norm hx)

theorem unit_base (hx : x ∈ cone p) (ht : 0 < total p x) : unitVec p x ∈ baseSet p := by
  refine ⟨cone_smul hx (inv_pos.mpr ht).le,?_⟩
  rw [unitVec,map_smul,smul_eq_mul,inv_mul_cancel₀ ht.ne']

theorem unit_rep (ht : 0 < total p x) : total p x • unitVec p x = x :=
  smul_inv_smul₀ ht.ne' _

theorem norm_of_base (h : Standard p) (hx : x ∈ baseSet p) : ‖x‖ ≤ 1 :=
  (h.norm hx.1).trans_eq hx.2

end Suspend

end PMix.Fixed

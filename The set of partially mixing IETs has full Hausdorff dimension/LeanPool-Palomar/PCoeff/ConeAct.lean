module

public import PCoeff.ConeBase

/-! # Normalized action of chronological matrix products -/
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


theorem total_mono (h : Walk p l q) (hp : p.Valid) (hx : x ∈ cone p) :
    total p x ≤ total q (undo l x) := by
  rw [total_eq,total_eq]
  exact Finset.sum_le_sum fun i _ ↦ height_mono h hp hx i

theorem act_base (h : Walk p l q) (hp : p.Valid) (hx : x ∈ baseSet p) :
    act q l x ∈ baseSet q :=
  unit_base (undo_cone h hp hx.1) ((show 0 < total p x by rw [hx.2]; norm_num).trans_le
    (total_mono h hp hx.1))

theorem unit_scale (x : Fin k → ℝ) (ht : t ≠ 0) :
    unitVec p (t • x) = unitVec p x := by
  rw [unitVec,unitVec,map_smul,smul_eq_mul,smul_smul,_root_.mul_inv_rev,mul_assoc,
    inv_mul_cancel₀ ht,mul_one]

theorem act_append (h : Walk p l q) (g : Walk q v r) (hp : p.Valid)
    (hx : x ∈ baseSet p) : act r (l++v) x = act r v (act q l x) := by
  have ht : 0 < total q (undo l x) :=
    lt_of_lt_of_le (by rw [hx.2]; norm_num) (total_mono h hp hx.1)
  rw [act,undo_append h g,act,act,show unitVec q (undo l x) =
    (total q (undo l x))⁻¹ • undo l x by rfl,map_smul,unit_scale _ (inv_ne_zero ht.ne')]

theorem act_nil (hx : x ∈ baseSet p) : act p [] x = x := by
  simp [act,unitVec,undo,product,hx.2]

theorem act_cont (h : Walk p l q) (hp : p.Valid) : ContinuousOn (act q l) (baseSet p) := by
  have ht : ∀ x ∈ baseSet p, total q (undo l x) ≠ 0 := fun x hx ↦
    ne_of_gt (lt_of_lt_of_le (by rw [hx.2]; norm_num) (total_mono h hp hx.1))
  have hc := (undo l).continuous_of_finiteDimensional
  exact (((total q).continuous_of_finiteDimensional.comp hc).continuousOn.inv₀ ht).smul hc.continuousOn

theorem Standard.base_compact (h : Standard p) : IsCompact (baseSet p) := by
  have hc : IsClosed (baseSet p) := (cone_closed p).inter
    (isClosed_eq (total p).continuous_of_finiteDimensional continuous_const)
  exact (isCompact_closedBall 0 1).of_isClosed_subset hc fun x hx ↦ by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact norm_of_base h hx

end Suspend

end PMix.Fixed

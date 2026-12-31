module

public import PMix.HistoryStationary
public import PMix.BaseHeight

/-! # Uniform width, height and return bounds for all limiting states -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
namespace Admitted
variable (A : U.Admitted ω D δ)

include A

theorem bounds (u : U.states ω) : u.val ∈ U.box δ D.B :=
  (U.box_compact δ D.B).isClosed.mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
    (Eventually.of_forall (U.in_box ω A.reg))

theorem lower_roof (u : U.states ω) (i : Fin (n+2)) : δ ≤ u.val.1.2 i := by
  have h : MapClusterPt u.val atTop (U.cell ω) := u.property
  exact (isClosed_le continuous_const (show Continuous (fun z : U.Cell ↦ z.1.2 i)
    by fun_prop)).mem_of_mapClusterPt h (Eventually.of_forall fun b ↦ by
      change δ ≤ (U.scaleAt ω b)⁻¹ * U.roofAt ω b i
      rw [le_inv_mul_iff₀ (show 0 < U.scaleAt ω b from (A.reg.at_height b).pos),mul_comm _ δ]
      exact (A.reg.at_height b).spread i)

omit A in
theorem entry (U : Atlas n) (t : Fin U.L.m) (i j : Fin (n+2)) :
    0 < product ℝ (U.path [t]) i j := by
  rw [U.path_matrix,show multiply U.family.A [t] = U.family.A t by simp [multiply]]
  exact zero_lt_one.trans_le (U.M.grouped_positive U.hd (U.L.label t) i j)

theorem common (u : U.states ω) (i : Fin (n+2)) :
    D.B⁻¹ * δ ≤ u.val.2.1 * u.val.1.2 i :=
  mul_le_mul (A.bounds u).2.1.1 (A.lower_roof u i) A.reg.rich.pos.le (A.ratio u).1.le

end Admitted
end PMix.Reversal.Atlas

module

public import PMix.LimitWidth
public import PMix.LimitRoom

/-! # Realization of simultaneous limit data as a reversal layout -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology

variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}


theorem limit_layout (hn : 2 ≤ n) (he : Even n) (hU : Favorable U.M)
    (reg : Regular D δ U.family.initialHeight ω)
    {w r : Row (n+2)} (hw : MapClusterPt w atTop (U.wAt ω))
    (hr : MapClusterPt r atTop (U.rAt ω)) :
    Nonempty (Figure.Layout w r) := by
  obtain ⟨a,d,hv,hb⟩ := U.limit_room ω hU reg hr
  obtain ⟨s,hs,u,rfl⟩ := U.limit_width ω reg hw
  have hs' : 0 < s := zero_lt_one.trans_le hs
  refine ⟨⟨by omega,he.add_one,?_,?_,a,d,hv,hb,reg.limit_independent hr⟩⟩
  · exact fun i ↦ mul_pos hs' ((U.tail_norm u 0).1 i)
  exact fun _ _ hi hj ↦ mul_lt_mul_of_pos_left (U.tail_order u 0 hU hi hj) hs'

end PMix.Reversal.Atlas

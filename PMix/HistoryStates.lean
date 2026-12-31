module

public import PMix.HistoryCell

/-! # Genuine limiting parameter states -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} (U : Atlas n) (ω : ℕ → Fin U.L.m) {δ : ℝ} {D : Settings U.family.A}

def states (U : Atlas n) (ω : ℕ → Fin U.L.m) := {u | MapClusterPt u atTop (U.cell ω)}

theorem state_compact (reg : Regular D δ U.family.initialHeight ω) :
    IsCompact (U.states ω) := by
  have hc := U.box_compact δ D.B
  refine hc.of_isClosed_subset ?_ fun _ hu ↦
    hc.isClosed.mem_of_mapClusterPt hu (Eventually.of_forall (U.in_box ω reg))
  exact isClosed_setOfPred_clusterPt

structure Admitted (U : Atlas n) (ω : ℕ → Fin U.L.m) (D : Settings U.family.A)
    (δ : ℝ) : Prop where
  many : 2 ≤ n
  even : Even n
  fav : Favorable U.M
  reg : Regular D δ U.family.initialHeight ω

variable {U ω} (A : U.Admitted ω D δ)
include A

theorem Admitted.realize (u : U.states ω) : Nonempty (Figure.Layout u.val.1.1 u.val.1.2) := by
  have h : MapClusterPt u.val atTop (U.cell ω) := u.property
  obtain ⟨p,hp,ht⟩ := h.tendsto_subseq
  have hw := ht.fst_nhds.fst_nhds.mapClusterPt
  have hr := ht.fst_nhds.snd_nhds.mapClusterPt
  exact U.limit_layout ω A.many A.even A.fav A.reg
    (MapClusterPt.of_comp hp.tendsto_atTop hw)
    (MapClusterPt.of_comp hp.tendsto_atTop hr)

def Admitted.layout (A : U.Admitted ω D δ) (u : U.states ω) :=
  Classical.choice (A.realize u)

theorem Admitted.ratio (u : U.states ω) :
    0 < u.val.2.1 ∧ u.val.2.1 ≤ 2⁻¹ := by
  have ht := (U.box_compact δ D.B).isClosed.mem_of_mapClusterPt
    (show MapClusterPt u.val atTop (U.cell ω) from u.property)
    (Eventually.of_forall (U.in_box ω A.reg))
  exact ⟨(inv_pos.mpr (D.stretch u.val.2.2).pos).trans_le ht.2.1.1,ht.2.1.2⟩

end PMix.Reversal.Atlas

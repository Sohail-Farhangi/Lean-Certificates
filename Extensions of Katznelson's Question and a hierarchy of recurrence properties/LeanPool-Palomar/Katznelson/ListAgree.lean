module
public import Katznelson.ListView

/-! Closed, nested comparison relations whose intersection is the diagonal, including negative coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists Limit Filter Topology
open scoped Tower.Chain ENNReal

abbrev streamTop : TopologicalSpace (Limit.Stream V) := by infer_instance
attribute [local instance] streamTop

variable {x y : Stream V} {t u : ℕ}

theorem restrict (h : Agree u x y) (ht : t ≤ u) : Agree t x y := by
  intro z hz
  rw [window,mem_Icc] at hz
  obtain ⟨hp,hb,hd⟩ := snap_iff.mp (h z (mem_Icc.mpr (by omega)))
  exact snap_iff.mpr ⟨hp,fun i hi k hk => hb i (hi.trans_le ht) k (hk.trans_le ht),
    fun i hi => hd i (hi.trans_le ht)⟩

theorem identify (h : ∀ i, Agree i x y) : x = y := by
  funext z
  have all (i : ℕ) := snap_iff.mp (h (i+z.natAbs) z (mem_Icc.mpr (by omega)))
  refine Prod.ext (all 0).1 (Prod.ext ?_ ?_)
  · funext i k
    exact (all (i+k+1)).2.1 i (by omega) k (by omega)
  funext i
  exact (all (i+1)).2.2 i (by omega)

theorem agree_closed (t : ℕ) : IsClosed {p : Stream V × Stream V | Agree t p.1 p.2} := by
  simp only [Agree,Set.ofPred_forall]
  exact isClosed_iInter fun z => isClosed_iInter fun _ =>
    isClosed_eq ((snap_cont t).comp ((continuous_apply z).comp continuous_fst))
      ((snap_cont t).comp ((continuous_apply z).comp continuous_snd))

end Katznelson.Refresh
end

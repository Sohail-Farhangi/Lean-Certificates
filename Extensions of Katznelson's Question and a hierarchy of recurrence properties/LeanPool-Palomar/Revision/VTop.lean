module
public import Revision.VDiv

/-! Joint continuity on the vertical group by a closed graph test. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive
variable {X Y : Type} [MetricSpace X] [CompactSpace X] [TopologicalSpace Y] [T2Space Y]
    {T : System X} [Fact (Distal T)] {S : System Y} {π : X → Y} {d : X → X → ℝ}

theorem vertical_cont (hp : Continuous π) (ht : ∀ i x, π (T i x) = S i (π x))
    (hd : RelativeMetric T π d) :
    Continuous (fun z : vertical T π × vertical T π => z.1⁻¹ * z.2) := by
  have : CompactSpace (vertical T π) := vertical_compact T π hp
  apply continuous_of_isClosed_graph
  change IsClosed {z : (vertical T π × vertical T π) × vertical T π |
    z.1.1⁻¹ * z.1.2 = z.2}
  simp only [vertical_div hp ht hd,Set.ofPred_forall]
  refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun he => ?_
  refine isClosed_eq ?_ ?_
  · exact hd.cont.comp_continuous
      (((vx_cont T π x).comp (continuous_fst.comp continuous_fst)).prodMk
        ((vx_cont T π y).comp (continuous_snd.comp continuous_fst)))
      (fun z => (z.1.1.property x).trans (he.trans (z.1.2.property y).symm))
  exact hd.cont.comp_continuous
    (continuous_const.prodMk ((vx_cont T π y).comp continuous_snd))
    (fun z => he.trans (z.2.property y).symm)

theorem vertical_top (hp : Continuous π) (ht : ∀ i x, π (T i x) = S i (π x))
    (hd : RelativeMetric T π d) :
    IsTopologicalGroup (vertical T π) := by
  have h := vertical_cont hp ht hd
  have hi : Continuous (fun x : vertical T π => x⁻¹) := by
    simpa only [Function.comp_def,mul_one] using h.comp
      (continuous_id'.prodMk (continuous_const (y:=(1:vertical T π))))
  refine { continuous_inv := hi, continuous_mul := ?_ }
  simpa only [Function.comp_def,inv_inv] using
    h.comp ((hi.comp continuous_fst).prodMk continuous_snd)

end Katznelson.Hull
end

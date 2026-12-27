module
public import Revision.UResults

/-! Pointwise limits preserve the prescribed distance on every fiber. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function



open Drive
variable {X Y : Type} [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    {T : System X} {S : System Y} {π : X → Y} {d : X → X → ℝ}

theorem fiber_dist (hp : Continuous π) (ht : ∀ i x, π (T i x) = S i (π x))
    (hd : RelativeMetric T π d) (p : E T) {x y} (he : π x = π y) :
    d (p.val x) (p.val y) = d x y := by
  let O := Set.range fun i => (T i x,T i y)
  have hh : (p.val x,p.val y) ∈ closure O := by
    refine MapsTo.closure (f:=fun f : X → X => (f x,f y)) ?_
      ((continuous_apply x).prodMk (continuous_apply y)) p.mem
    rintro _ ⟨i,rfl⟩
    exact ⟨i,rfl⟩
  have hf : closure O ⊆ {p : X × X | π p.1 = π p.2} := by
    refine closure_minimal ?_ (isClosed_eq (hp.comp continuous_fst) (hp.comp continuous_snd))
    rintro _ ⟨i,rfl⟩
    exact (ht i x).trans ((congrArg (S i) he).trans (ht i y).symm)
  have hd' : Set.MapsTo (Function.uncurry d) O {d x y} := by
    rintro _ ⟨i,rfl⟩
    exact hd.isom i x y he
  have h := hd'.closure_of_continuousOn (hd.cont.mono hf) hh
  rwa [closure_singleton,Set.mem_singleton_iff,Function.uncurry_apply_pair] at h

end Katznelson.Hull
end

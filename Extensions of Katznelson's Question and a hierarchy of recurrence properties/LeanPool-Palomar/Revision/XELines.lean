module
public import Revision.XEStability
public import Revision.XESlice

/-! Tuples in a closed arithmetic progression space admit diagonal shifts and changes of slope. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X]

variable {I : Type} (T : System X) (u : I → ℤ)

def row (n : ℤ) (x : X) : Tuple X I := (x, fun i => T (u i*n) x)
def lines : Set (Tuple X I) := closure (Set.range (fun a : ℤ × X => row T u a.1 a.2))
def motion (m n : ℤ) : Pack T I := (Hull.step T m, fun i => Hull.step T (m+u i*n))

theorem on_line (m n : ℤ) : motion T u m n ∈ Holds T (lines T u) := by
  have hc : Continuous (enact (motion T u m n)) :=
    ((T.cont _).comp continuous_fst).prodMk (continuous_pi fun _ =>
      (T.cont _).comp ((continuous_apply _).comp continuous_snd))
  apply Set.MapsTo.closure _ hc
  rintro _ ⟨⟨b,x⟩,rfl⟩
  refine ⟨(n+b,T m x),Prod.ext rfl (funext fun i => ?_)⟩
  change T (u i*(n+b)) (T m x) = T (m+u i*n) (T (u i*b) x)
  rw [← T.add,← T.add]
  rw [show u i*(n+b)+m = m+u i*n+u i*b by ring]

theorem on_diagonal (p : E T) : (p,fun _ => p) ∈ Holds T (lines T u) := by
  have hc : Continuous (fun q : E T => (q,fun _ : I => q)) :=
    continuous_id.prodMk (continuous_pi fun _ => continuous_id)
  refine closure_minimal (s:=Set.range (Hull.step T))
    (t:=(fun q : E T => (q,fun _ : I => q)) ⁻¹' Holds T (lines T u)) ?_
    ((closed_holds isClosed_closure).preimage hc) (dense_step T p)
  rintro _ ⟨n,rfl⟩
  simpa only [Set.mem_preimage,motion,mul_zero,add_zero] using on_line T u n 0


end Katznelson.Progression
end

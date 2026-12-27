module
public import Revision.Group
public import Mathlib.Topology.Maps.Proper.Basic

/-! The correspondence of simultaneous orbit limits is multiplicatively closed. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {A : Type} [Monoid A] [TopologicalSpace A] [SeparatelyContinuousMul A]
  {X : Type} [MetricSpace X] [CompactSpace X] (a : A) (T : System X)
  [hd : Fact (Drive.Distal T)]

def tail (k : ℕ) : Set (A × E T) := (fun n : ℕ => (a^n,step T n)) '' Set.Ici k
def links : Set (A × E T) := ⋂ k : ℕ, closure (tail a T k)

omit [SeparatelyContinuousMul A] [CompactSpace X] hd in
theorem links_closed : IsClosed (links a T) := isClosed_iInter fun _ => isClosed_closure

omit hd [CompactSpace X] in
theorem link_mul {b c : A} {p q : E T}
    (hb : (b,p) ∈ links a T) (hc : (c,q) ∈ links a T) :
    (b*c,p*q) ∈ links a T := by
  refine Set.mem_iInter.mpr fun k => ?_
  have h₁ : Continuous fun y : A × E T => (y.1*c,y.2*q) :=
    (continuous_fst.mul_const c).prodMk ((right T q).comp continuous_snd)
  refine closure_minimal (t := (fun y : A × E T => (y.1*c,y.2*q)) ⁻¹' closure (tail a T k))
    ?_ (isClosed_closure.preimage h₁) (Set.mem_iInter.mp hb k)
  rintro _ ⟨m,hm,rfl⟩
  have h₂ : Continuous fun z : A × E T => (a^m*z.1,step T m*z.2) :=
    ((continuous_const_mul _).comp continuous_fst).prodMk ((left T m).comp continuous_snd)
  refine MapsTo.closure ?_ h₂ (Set.mem_iInter.mp hc k)
  rintro _ ⟨n,hn,rfl⟩
  exact ⟨m+n,(show k ≤ m from hm).trans (Nat.le_add_right _ _),by
    simp only [pow_add,Nat.cast_add,step_add]⟩

theorem link_pow {p : E T} (hp : (a,p) ∈ links a T) (n : ℕ) (hn : 0 < n) :
    (a^n,p^n) ∈ links a T := by
  induction n,hn using Nat.le_induction with
  | base => simpa
  | succ n _ ih =>
    rw [pow_succ,pow_succ]
    exact link_mul a T ih hp

end Katznelson.Hull
end

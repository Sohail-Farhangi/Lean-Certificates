module
public import Revision.Distal
public import Revision.Veil
public import Katznelson.OrbitBack
public import Mathlib.Algebra.Group.MinimalAxioms

/-! The enveloping group of a distal action. Inversion is not assumed continuous. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {X : Type} [TopologicalSpace X] (T : System X)

def limits : Set (X → X) := closure (Set.range T.run)

theorem mul_mem {p q : X → X} (hp : p ∈ limits T) (hq : q ∈ limits T) :
    p ∘ q ∈ limits T := by
  have hc : Continuous (fun f : X → X => f ∘ q) :=
    continuous_pi fun _ => continuous_apply _
  refine closure_minimal (t := (fun f => f ∘ q) ⁻¹' limits T) ?_
    (isClosed_closure.preimage hc) hp
  rintro _ ⟨a,rfl⟩
  have hc' : Continuous (fun f : X → X => T a ∘ f) :=
    continuous_pi fun _ => (T.cont _).comp (continuous_apply _)
  refine MapsTo.closure ?_ hc' hq
  rintro _ ⟨b,rfl⟩
  exact ⟨a+b,funext (T.add a b)⟩

theorem inject {p : X → X} (hp : p ∈ limits T) (hd : Drive.Distal T) : Injective p := by
  intro x y h
  apply hd x y (p y)
  have hc : Continuous fun f : X → X => (f x,f y) :=
    (continuous_apply x).prodMk (continuous_apply y)
  rw [show (p y,p y) = (p x,p y) by rw [h]]
  refine MapsTo.closure ?_ hc hp
  rintro _ ⟨n,rfl⟩
  exact Set.mem_range_self n

structure E where
  val : X → X
  mem : val ∈ limits T

instance : TopologicalSpace (E T) := .induced E.val inferInstance
instance : Mul (E T) := ⟨fun p q => ⟨p.val ∘ q.val,mul_mem T p.mem q.mem⟩⟩
instance : One (E T) := ⟨⟨id,subset_closure ⟨0,funext T.zero⟩⟩⟩

theorem ee {p q : E T} (h : p.val = q.val) : p = q := by
  cases p
  cases q
  congr

theorem em : IsEmbedding (E.val (T:=T)) := ⟨⟨rfl⟩,fun _ _ => ee T⟩
instance [CompactSpace X] : CompactSpace (E T) := by
  constructor
  rw [(em T).isCompact_iff, Set.image_univ]
  have hr : Set.range (E.val (T:=T)) = limits T := by
    ext x
    exact ⟨by rintro ⟨p,rfl⟩; exact p.mem,fun h => ⟨⟨x,h⟩,rfl⟩⟩
  rw [hr]
  exact isClosed_closure.isCompact
instance [T2Space X] : T2Space (E T) := (em T).t2Space
def step (n : ℤ) : E T := ⟨T n,subset_closure ⟨n,rfl⟩⟩
theorem step_add (n m : ℤ) : step T (n+m) = step T n * step T m :=
  ee T (funext (T.add n m))
theorem dense_step : DenseRange (step T) := by
  intro p
  rw [(em T).closure_eq_preimage_closure_image,← Set.range_comp]
  exact p.mem

end Katznelson.Hull
end

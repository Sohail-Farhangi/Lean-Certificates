module
public import NilBohr.HKMDistal

@[expose] public section
noncomputable section
namespace Katznelson.Steps
open Function Set Filter Topology

variable {X : Type} [TopologicalSpace X] (T : X → X)

def Env := closure (range fun n : ℕ => T^[n+1])
def Orb (x : X) := closure (range fun n : ℕ => T^[n+1] x)

variable {T}

theorem comp_mem (ht : Continuous T) {p q : X → X} (hp : p ∈ Env T) (hq : q ∈ Env T) :
    p ∘ q ∈ Env T := by
  have hc : Continuous (fun f : X → X => f ∘ q) :=
    continuous_pi fun x => continuous_apply _
  refine closure_minimal (t := (fun f => f ∘ q) ⁻¹' Env T) ?_
    (isClosed_closure.preimage hc) hp
  rintro _ ⟨a,rfl⟩
  have hc' : Continuous (fun f : X → X => T^[a+1] ∘ f) :=
    continuous_pi fun x => (ht.iterate _).comp (continuous_apply _)
  refine MapsTo.closure ?_ hc' hq
  rintro _ ⟨b,rfl⟩
  exact ⟨a+1+b,by dsimp only; rw [add_assoc (a+1) b 1,iterate_add]⟩

variable [CompactSpace X] [T2Space X]

theorem recover (ht : Continuous T) (hd : ∀ p ∈ Env T, Injective p)
    {x y : X} (h : y ∈ Orb T x) : x ∈ Orb T y := by
  have hy : y ∈ (fun f => f x) '' Env T := by
    refine closure_minimal ?_ (isClosed_closure.isCompact.image (continuous_apply x)).isClosed h
    rintro _ ⟨n,rfl⟩
    exact ⟨_,subset_closure ⟨n,rfl⟩,rfl⟩
  obtain ⟨p,hp,rfl⟩ := hy
  let : Semigroup (X → X) := { mul := fun f g => f ∘ g, mul_assoc := fun _ _ _ => rfl }
  have hc : ∀ g : X → X, Continuous (· * g) :=
    fun g => continuous_pi fun z => continuous_apply (g z)
  let J := (fun q : X → X => q * p) '' Env T
  have hj : IsCompact J := isClosed_closure.isCompact.image (hc p)
  have hmul : ∀ f ∈ J, ∀ g ∈ J, f * g ∈ J := by
    rintro _ ⟨r,hr,rfl⟩ _ ⟨s,hs,rfl⟩
    exact ⟨_,comp_mem ht (comp_mem ht hr hp) hs,rfl⟩
  obtain ⟨e,⟨q,hq,rfl⟩,he⟩ := exists_idempotent_in_compact_subsemigroup hc J
    ⟨_,p,hp,rfl⟩ hj hmul
  have hx : q (p x) = x := hd _ (comp_mem ht hq hp) (congrFun he x)
  have hh : q (p x) ∈ Orb T (p x) := by
    refine MapsTo.closure ?_ (continuous_apply (p x)) hq
    rintro _ ⟨n,rfl⟩
    exact ⟨n,rfl⟩
  rwa [hx] at hh

end Katznelson.Steps
end

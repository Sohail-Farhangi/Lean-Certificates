module

public import NilBohr.ComponentsDefs
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Algebra.Group.Neighborhood

/-!
# The path group and contractible loops

The compact-open group of paths starting at the identity is used with
its pointwise multiplication. Contractible loops form a normal subgroup.
The endpoint homomorphism factors through the quotient.
-/

@[expose] public section
noncomputable section

namespace NilBohr.NilSystems.Components

open Set Function Topology
open scoped unitInterval

variable {G : Type} [Group G] [TopologicalSpace G]

/-- A loop based at the identity contracts relative to its endpoints. -/
def Contract (f : C(I,G)) : Prop :=
  ∃ F : C(I × I,G), (∀ t, F (0,t) = f t) ∧ (∀ t, F (1,t) = 1) ∧
    (∀ t, F (t,0) = 1) ∧ (∀ t, F (t,1) = 1)

/-- Triviality of the fundamental group at the identity. -/
def LoopsContract (H : Type) [Group H] [TopologicalSpace H] : Prop :=
  ∀ f : C(I,H), f 0 = 1 → f 1 = 1 → Contract f

namespace PathCover

variable [IsTopologicalGroup G]

/-- For locally compact domain, pointwise group operations are continuous
also in the noncommutative case. -/
instance pathTopGroup : IsTopologicalGroup C(I,G) where
  continuous_inv := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_eval.inv

variable (G)

def paths : Subgroup C(I,G) where
  carrier := {f | f 0 = 1}
  one_mem' := rfl
  mul_mem' := fun {f g} hf hg => by
    change f 0 * g 0 = 1
    rw [show f 0 = 1 from hf, show g 0 = 1 from hg,mul_one]
  inv_mem' := fun {f} hf => by
    change (f 0)⁻¹ = 1
    rw [show f 0 = 1 from hf,inv_one]

def endpoint : paths G →* G where
  toFun f := f.val 1
  map_one' := rfl
  map_mul' _ _ := rfl

theorem endpoint_cont : Continuous (endpoint G) :=
  (continuous_eval_const _).comp continuous_subtype_val

theorem endpoint_onto [PathConnectedSpace G] : Surjective (endpoint G) := by
  intro x
  let p := PathConnectedSpace.somePath 1 x
  exact ⟨⟨p.toContinuousMap,p.source⟩,p.target⟩

def nullLoops : Subgroup (paths G) where
  carrier := {f | Contract f.val}
  one_mem' := ⟨1, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨F,hf,hf',hf₀,hf₁⟩ ⟨A,ha,ha',ha₀,ha₁⟩
    refine ⟨F*A,?_,?_,?_,?_⟩
    · intro t
      exact (ContinuousMap.mul_apply F A _).trans (congrArg₂ (· * ·) (hf t) (ha t))
    · intro t; rw [ContinuousMap.mul_apply,hf',ha',mul_one]
    · intro t; rw [ContinuousMap.mul_apply,hf₀,ha₀,mul_one]
    · intro t; rw [ContinuousMap.mul_apply,hf₁,ha₁,mul_one]
  inv_mem' := by
    rintro f ⟨F,hf,hf',hf₀,hf₁⟩
    refine ⟨F⁻¹,?_,?_,?_,?_⟩
    · intro t
      exact congrArg Inv.inv (hf t)
    · intro t; rw [ContinuousMap.inv_apply,hf',inv_one]
    · intro t; rw [ContinuousMap.inv_apply,hf₀,inv_one]
    · intro t; rw [ContinuousMap.inv_apply,hf₁,inv_one]

instance null_normal : (nullLoops G).Normal := by
  constructor
  rintro f ⟨F,hf,hf',hf₀,hf₁⟩ g
  let A : C(I × I,G) := ⟨fun z => g.val z.2,g.val.continuous.comp continuous_snd⟩
  refine ⟨A * F * A⁻¹,?_,?_,?_,?_⟩
  · intro t
    change A (0,t) * F (0,t) * (A (0,t))⁻¹ = _
    rw [hf]; rfl
  · intro t; simp only [ContinuousMap.mul_apply,ContinuousMap.inv_apply,hf',mul_one,mul_inv_cancel]
  · intro t; simp only [ContinuousMap.mul_apply,ContinuousMap.inv_apply,hf₀,mul_one,mul_inv_cancel]
  · intro t; simp only [ContinuousMap.mul_apply,ContinuousMap.inv_apply,hf₁,mul_one,mul_inv_cancel]

theorem null_le : nullLoops G ≤ (endpoint G).ker := by
  rintro f ⟨F,hf,_,_,hf₁⟩
  exact (hf 1).symm.trans (hf₁ 0)

abbrev Cover := (paths G) ⧸ nullLoops G

def π : Cover G →* G := QuotientGroup.lift (nullLoops G) (endpoint G) (null_le G)

theorem π_mk (f : paths G) : π G (f : Cover G) = endpoint G f := rfl

theorem π_cont : Continuous (π G) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (endpoint_cont G)

theorem π_onto [PathConnectedSpace G] : Surjective (π G) := by
  intro x
  obtain ⟨f,rfl⟩ := endpoint_onto G x
  exact ⟨(f : Cover G),rfl⟩

end PathCover

end NilBohr.NilSystems.Components

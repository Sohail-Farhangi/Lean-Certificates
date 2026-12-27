module
public import Katznelson.Binary
public import Katznelson.Banach
public import Katznelson.UniformOrbits
public import Szemeredi.Maximize

/-! The orbit closure of a named subset of ℤ; no minimality assumption in §§1.1 and 3.2. -/
@[expose] public section
noncomputable section
namespace Katznelson.Correspondence
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory Paper
open scoped ENNReal BoundedContinuousFunction

open Classical in
def word (A : Set ℤ) : Bits := fun i => decide (i ∈ A)

variable (A : Set ℤ)
def Y := closure (Set.range fun a : ℤ => σ a (word A))

def atShift (a : ℤ) : Y A :=
  ⟨σ a (word A),subset_closure ⟨a,rfl⟩⟩
instance : CompactSpace (Y A) := isCompact_iff_compactSpace.mp isClosed_closure.isCompact
instance : Nonempty (Y A) := ⟨atShift A 0⟩

theorem stable : σ.Invariant (Y A) := by
  intro j
  apply Set.MapsTo.closure _ (σ.cont j)
  rintro _ ⟨a,rfl⟩
  exact ⟨j+a,σ.add _ _ _⟩

abbrev shift := σ.Restricted (Y A) (stable A)
def one : Set (Y A) := {x | x.val 0 = true}

theorem clopen : IsClopen (one A) := by
  have hc : Continuous (fun x : Y A => x.val 0) :=
    (continuous_apply (0:ℤ)).comp continuous_subtype_val
  exact ⟨(isClosed_discrete {true}).preimage hc,(isOpen_discrete {true}).preimage hc⟩

theorem avoids {R : Set ℕ} (h : Independent A R) (n : ℕ) (hn : n ∈ R) (hp : 0 < n) :
    one A ∩ shift A n ⁻¹' one A = ∅ := by
  let F := {x : Bits | x 0 = true} ∩ {x : Bits | x n = true}
  have ho : IsOpen F := ((isOpen_discrete {true}).preimage (show Continuous (fun x : Bits => x 0) from continuous_apply _)).inter
    ((isOpen_discrete {true}).preimage (show Continuous (fun x : Bits => x n) from continuous_apply _))
  have hu : Y A ⊆ Fᶜ := by
    apply closure_minimal _ ho.isClosed_compl
    rintro _ ⟨a,rfl⟩ ⟨ha,hb⟩
    change word A (0+a) = true at ha
    change word A (n+a) = true at hb
    simp only [word,decide_eq_true_eq,zero_add,add_comm (n:ℤ)] at ha hb
    exact h n hn hp a ha hb
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨ha,hb⟩
  apply hu x.property
  exact ⟨ha,by change x.val (0+n) = true at hb; rwa [zero_add] at hb⟩

end Katznelson.Correspondence
end

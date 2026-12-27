module
public import Revision.XEInverse

/-! The closed subgroup of coordinatewise Ellis maps preserving a closed set of configurations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive
variable {X : Type} [MetricSpace X] {T : System X}

variable {I : Type}

abbrev Pack (T : System X) (I : Type) := E T × (I → E T)
abbrev Tuple (X I : Type) := X × (I → X)
def enact (p : Pack T I) (a : Tuple X I) : Tuple X I :=
  (p.1.val a.1,fun i => (p.2 i).val (a.2 i))

theorem cont_pack (q : Pack T I) : Continuous fun p => p*q :=
  ((Hull.right T q.1).comp continuous_fst).prodMk (continuous_pi fun i =>
    (Hull.right T (q.2 i)).comp ((continuous_apply i).comp continuous_snd))

def Holds (T : System X) (C : Set (Tuple X I)) : Set (Pack T I) :=
  {p | ∀ z ∈ C, enact p z ∈ C}

theorem closed_holds {C : Set (Tuple X I)} (hc : IsClosed C) : IsClosed (Holds T C) := by
  simp only [Holds,Set.ofPred_forall]
  refine isClosed_iInter fun z => isClosed_iInter fun _ => hc.preimage
    (show Continuous fun p : Pack T I => enact p z from ?_)
  exact ((ellis_eval T _).comp continuous_fst).prodMk (continuous_pi fun i =>
    (ellis_eval T _).comp ((continuous_apply i).comp continuous_snd))

theorem stable_mul {C : Set (Tuple X I)} (p : Pack T I) (hp : p ∈ Holds T C)
    (q : Pack T I) (hq : q ∈ Holds T C) : p*q ∈ Holds T C :=
  fun z hz => hp _ (hq z hz)

variable [CompactSpace X]

def symmetries (T : System X) [Fact (Distal T)] (C : Set (Tuple X I)) (hc : IsClosed C) :
    Subgroup (Pack T I) where
  carrier := Holds T C
  one_mem' := fun _ hz => hz
  mul_mem' {p q} := fun hp => stable_mul p hp q
  inv_mem' {p} := inverse_mem cont_pack _ (closed_holds hc) stable_mul p


end Katznelson.Progression
end

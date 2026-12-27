module
public import Revision.Envelope

/-! Ellis's idempotent lemma supplies inverse transformations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set TopologicalSpace Filter Topology Function


variable {X : Type} [TopologicalSpace X] (T : System X)
theorem right (p : E T) : Continuous fun x => x*p :=
  (em T).continuous_iff.mpr (continuous_pi fun x => (continuous_apply (p.val x)).comp (em T).continuous)
theorem left (n : ℤ) : Continuous fun x => step T n*x :=
  (em T).continuous_iff.mpr (continuous_pi fun _ =>
    (T.cont n).comp ((continuous_apply _).comp (em T).continuous))

variable [CompactSpace X] [T2Space X] [hd : Fact (Drive.Distal T)]

include hd in
theorem left_inv (p : E T) : ∃ q : E T, q*p = 1 := by
  let : Semigroup (E T) := { mul_assoc := fun _ _ _ => ee T rfl }
  let J := Set.range (fun q : E T => q*p)
  have hmul : ∀ x ∈ J, ∀ y ∈ J, x*y ∈ J := by
    rintro _ ⟨r,rfl⟩ _ ⟨s,rfl⟩
    exact ⟨(r*p)*s,mul_assoc _ _ _⟩
  obtain ⟨e,⟨q,rfl⟩,he⟩ := exists_idempotent_in_compact_subsemigroup (right T) J
    (Set.range_nonempty _) (isCompact_range (right T p)) hmul
  exact ⟨q,ee T (funext fun x => inject T (q*p).mem hd.out (congrFun (congrArg E.val he) x))⟩

instance : Inv (E T) := ⟨fun p => (left_inv T p).choose⟩
instance : Group (E T) :=
  Group.ofLeftAxioms (fun _ _ _ => ee T rfl) (fun _ => ee T rfl)
    (fun p => (left_inv T p).choose_spec)
instance : RightCont (E T) where
  cont := right T
  many := (dense_step T).mono (by rintro _ ⟨n,rfl⟩; exact left T n)

end Katznelson.Hull
end

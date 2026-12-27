module
public import Revision.XAPeriods
public import Revision.XATop

/-! Read a constant orbit gap as a two-sided period of the image closure. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B]

omit [AddCommGroup B] [IsTopologicalAddGroup B] [T2Space B] [CompactSpace B] in
theorem eval_orbit {q : A → B} (h : q ∈ orbit p) (a : A) :
    q a ∈ closure (Set.range p) := by
  refine closure_minimal (t := {r | r a ∈ closure (Set.range p)}) ?_
    (isClosed_closure.preimage (continuous_apply a)) h
  rintro _ ⟨b,rfl⟩
  exact subset_closure ⟨a+b,rfl⟩

theorem const_period (hp : Fits d p) {c : B}
    (h : p + (fun _ => c) ∈ orbit p) : c ∈ periods (closure (Set.range p)) := by
  have he : p ∈ orbit p := by simpa only [shift_zero] using shift_orbit 0 p
  have hn : p + (fun _ => -c) ∈ orbit p := by
    apply between hp h he
    funext a
    simp
  intro x hx
  refine closure_minimal (t := {x | x+c ∈ closure (Set.range p) ∧ x-c ∈ closure (Set.range p)})
    ?_ (IsClosed.inter (isClosed_closure.preimage (show Continuous fun x : B => x+c by fun_prop))
      (isClosed_closure.preimage (show Continuous fun x : B => x-c by fun_prop))) hx
  rintro _ ⟨a,rfl⟩
  exact ⟨eval_orbit h a,by rw [sub_eq_add_neg]; exact eval_orbit hn a⟩


end Katznelson.Additive
end

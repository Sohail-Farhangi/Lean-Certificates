module
public import Revision.XAOrbit
public import Revision.XAIdem

/-! Transfer a constant gap between configurations back to the original polynomial. -/
@[expose] public section
noncomputable section
namespace Katznelson.Additive
open Finset
open Set Filter Topology Function
open TopologicalSpace


variable {A B : Type} [AddCommGroup A] [AddCommGroup B] [TopologicalSpace B]
    [IsTopologicalAddGroup B] [T2Space B] {u v : Transform A B} {d : ℕ} {p : A → B}

variable [CompactSpace B] {q : A → B}

theorem return_origin (hp : Fits d p) (h : q ∈ orbit p) : ∃ u, active u ∧ u q = p := by
  obtain ⟨v,hv,rfl⟩ := lift_orbit h
  obtain ⟨u,hu,he⟩ := get_idempotent hv
  exact ⟨u,hu,(hu.comp hv).fixed he hp⟩

theorem between (hp : Fits d p) {q r : A → B} (hq : q ∈ orbit p) (hr : r ∈ orbit p)
    {c : B} (h : r - q = fun _ => c) : p + (fun _ => c) ∈ orbit p := by
  obtain ⟨u,hu,huq⟩ := return_origin hp hq
  have he : u r = p + fun _ => c := by
    have hs := hu.sub r q
    rw [h,hu.constant,huq] at hs
    exact (sub_eq_iff_eq_add.mp hs.symm).trans (add_comm _ _)
  rw [← he]
  obtain ⟨v,hv,rfl⟩ := lift_orbit hr
  exact (hu.comp hv).mem _


end Katznelson.Additive
end

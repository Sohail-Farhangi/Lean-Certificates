module
public import Revision.GRow
public import Revision.GOne

/-! Every original observable can be read by a fixed row. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


open Classical
variable {A : Register}

theorem InReg.read {f : Time} (h : InReg A f) : ∃ r, f =ᶠ[around] A.time r := by
  induction h with
  | zero => exact ⟨0,Eventually.of_forall fun _ => (A.time_zero _).symm⟩
  | entry i j h =>
    refine ⟨fun a b => if b = j then (if a = i then 1 else 0) else 0,
      Eventually.of_forall fun t => ?_⟩
    rw [Register.time,Finset.sum_eq_single j]
    · simp [ite_mul,A.col_off h]
    · intro b _ hb
      simp [hb]
    simp
  | add _ _ hi hj =>
    obtain ⟨u,hu⟩ := hi
    obtain ⟨v,hv⟩ := hj
    refine ⟨u+v,?_⟩
    filter_upwards [hu,hv] with t ht hs
    simp only [ht,hs,Register.time_add]
  | agree _ he hi =>
    obtain ⟨u,hu⟩ := hi
    exact ⟨u,he.symm.trans hu⟩

theorem finite_rows {S : Set Time} (h : S.Finite) (hs : ∀ p ∈ S, IntegralCentered p) :
    ∃ (B : Register) (F : Set B.Row), F.Finite ∧
      ∀ᶠ t in around, ∀ p ∈ S, ∃ r ∈ F, p t = B.time r t := by
  obtain ⟨B,hB⟩ := together h hs
  choose r hr using fun p : S => (hB _ p.property).read
  have := h.fintype
  refine ⟨B,Set.range r,Set.finite_range _,?_⟩
  filter_upwards [eventually_all.mpr hr] with t ht p hp
  exact ⟨_,Set.mem_range_self (⟨p,hp⟩ : S),ht ⟨p,hp⟩⟩

end Katznelson.Expressions
end

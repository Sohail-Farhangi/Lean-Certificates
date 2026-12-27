module
public import Revision.XILocal
public import Mathlib.RingTheory.Polynomial.Basic

/-! A single bound for the denominators on an entire submodule, by Noetherianity. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {A W : Type} [CommRing A] [AddCommGroup W] [Module A W]
theorem uniform_exponent [IsNoetherian A W] (D : A) (U S : Submodule A W)
    (h : ∀ u ∈ U, ∃ n : ℕ, D ^ n • u ∈ S) :
    ∃ n : ℕ, ∀ u ∈ U, D ^ n • u ∈ S := by
  classical
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian U
  have hd (e : E) := h e (hE ▸ (Submodule.subset_span e.property :
    (e : W) ∈ Submodule.span A (E : Set W)))
  choose k hk using hd
  let n := ∑ e : E, k e
  refine ⟨n,?_⟩
  rw [← hE]
  intro u hu
  induction hu using Submodule.span_induction with
  | mem v hv =>
    let e : E := ⟨v,hv⟩
    have hle : k e ≤ n := Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
    rw [← Nat.sub_add_cancel hle,pow_add,mul_smul]
    exact S.smul_mem _ (hk e)
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact S.add_mem ha hb
  | smul r x _ hx => rw [smul_comm]; exact S.smul_mem r hx


end Katznelson.Substitutions
end

module
public import Revision.XIUnlift
public import Revision.XICancel

/-! A uniform integral membership test, via rational evaluations and a localized span. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

variable {I J K L B : Type} [Fintype I] [Fintype J] [CommRing B] [Algebra (M I) B]

theorem lattice (D : M I) [IsLocalization.Away D B] (hD : D ≠ 0)
    (V : K → J → M I) (H : L → J → ℚ)
    (h : ∀ l, liftVector B (liftQ (M I) (H l)) ∈ Submodule.span B
      (Set.range fun k => liftVector B (V k))) :
    ∃ n : ℕ, ∀ p : J → M I,
      (∀ x : I → ℚ, (fun j => eval x (p j)) ∈ Submodule.span ℚ (Set.range H)) →
      (∀ j, D ^ n ∣ p j) → p ∈ Submodule.span (M I) (Set.range V) := by
  let U := Submodule.span ℚ (Set.range H)
  let P := Submodule.span (M I) (liftQ (M I) '' (U : Set (J → ℚ)))
  let S := Submodule.span (M I) (Set.range V)
  let T := Submodule.span B (Set.range fun k => liftVector B (V k))
  have hs (a : J → ℚ) (ha : a ∈ U) : liftVector B (liftQ (M I) a) ∈ T := by
    induction ha using Submodule.span_induction with
    | mem u hu => obtain ⟨l,rfl⟩ := hu; exact h l
    | zero => convert T.zero_mem using 1; ext; simp [liftVector,liftQ]
    | add a b _ _ ha hb =>
      convert T.add_mem ha hb using 1
      ext; simp [liftVector,liftQ]
    | smul r a _ ha =>
      convert T.smul_mem (algebraMap (M I) B (algebraMap ℚ (M I) r)) ha using 1
      ext; simp [liftVector,liftQ]
  have hp (p : J → M I) (hh : p ∈ P) : liftVector B p ∈ T := by
    induction hh using Submodule.span_induction with
    | mem u hu => obtain ⟨a,ha,rfl⟩ := hu; exact hs a ha
    | zero => convert T.zero_mem using 1; ext; simp [liftVector]
    | add a b _ _ ha hb =>
      convert T.add_mem ha hb using 1
      ext; simp [liftVector]
    | smul r a _ ha =>
      convert T.smul_mem (algebraMap (M I) B r) ha using 1
      ext; simp [liftVector]
  obtain ⟨n,hn⟩ := uniform_exponent D P S (fun p hh => lift_span hD V (hp p hh))
  refine ⟨n,?_⟩
  intro p he hd
  choose q hq using hd
  have ep : p = D ^ n • q := funext hq
  subst p
  apply hn
  apply polynomial_in_span q U
  exact cancel_common (pow_ne_zero _ hD) q U he


end Katznelson.Substitutions
end

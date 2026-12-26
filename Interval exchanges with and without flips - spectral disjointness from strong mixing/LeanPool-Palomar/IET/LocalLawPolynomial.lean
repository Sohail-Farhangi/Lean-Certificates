module

public import IET.LocalLawKernel

/-! # Polynomial uniqueness in an arbitrary fixed frame

Adaptive bases are used only once per fibre to justify the
uniqueness theorem. The frames in the measurable cocycle may
then be any integral bases, obtained without choosing a realizing
sequence on the base space.
-/

@[expose] public section
noncomputable section
namespace IET.Clock

open IET.Boundary IET.Hierarchy IET.QuotientLine Filter MeasureTheory Set Mixing QuotientAddGroup
open scoped Topology

variable {G Δ : Type*} [AddCommGroup G] [AddCommGroup Δ] {k l : ℕ}

/-- Descend a split surjection whose kernel is prescribed. -/
def basisFromSection (K : AddSubgroup G) (q : G →+ Δ) (lift' : Δ →+ G)
    (hk : q.ker = K) (hl : ∀ a, q (lift' a) = a) : Δ ≃+ (G ⧸ K) where
  toFun a := mk' K (lift' a)
  invFun := lift K q (le_of_eq hk.symm)
  map_add' a b := by rw [map_add,map_add]
  left_inv := hl
  right_inv z := by
    obtain ⟨a,rfl⟩ := mk'_surjective K z
    change mk' K (lift' (q a)) = mk' K a
    rw [← sub_eq_zero,← map_sub]
    apply (eq_zero_iff _).mpr
    rw [← hk, AddMonoidHom.mem_ker,map_sub,hl,sub_self]

variable [MeasurableSpace Circle] [BorelSpace Circle]

omit [MeasurableSpace Circle] [BorelSpace Circle] in
theorem change_evaluation (e : G ≃+ (Fin l → ℤ)) (i : (Fin k → ℤ) ≃+ G)
    (χ : Phase G) (p : Polys k) :
    evaluation (coords e χ) (AddMonoidAlgebra.mapDomainRingEquiv ℂ (i.trans e) p) =
      evaluation (coords (AddEquiv.refl _) (pull i.toAddMonoidHom χ)) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add,map_add,map_add,ha,hb]
  | single a b =>
    rw [AddMonoidAlgebra.mapDomainRingEquiv_single,evaluation,evaluation,
      AddMonoidAlgebra.lift_single,AddMonoidAlgebra.lift_single,
      monomial_character e,monomial_character (AddEquiv.refl _),
      character_coords, character_coords]
    change b • wave (e.symm (e (i a))) χ = _
    rw [e.symm_apply_apply]
    rfl

variable {r : G →+ ℝ} {ν : Measure (Phase G)}

theorem Witness.polynomial (W : Witness r ν)
    (q : G →+ (Fin k → ℤ)) (l : (Fin k → ℤ) →+ G)
    (hk : q.ker = annihilator ν) (hl : ∀ a, q (l a) = a)
    {p : Polys k} (hp : p ≠ 0) :
    ∀ᵐ χ ∂ν.map (pull l), evaluation (coords (AddEquiv.refl _) χ) p ≠ 0 := by
  let i := basisFromSection (exactRel W.h) q l (hk.trans W.kernel) hl
  have he : ν.map (pull l) = W.model.ν.map (pullEquiv i) := by
    conv_lhs => rw [← W.projects.map_eq]
    rw [Measure.map_map (pull_measurable _) W.projects.measurable]
    rfl
  rw [he]
  have hm : MeasurePreserving (pullEquiv i) W.model.ν (W.model.ν.map (pullEquiv i)) :=
    ⟨(pullEquiv i).measurable,rfl⟩
  let e := W.model.frame.e
  let D := AddMonoidAlgebra.mapDomainRingEquiv ℂ (i.trans e)
  have hne : D p ≠ 0 := (map_ne_zero_iff D D.injective).mpr hp
  have hx := W.model.polynomial_unique W.decay hne
  filter_upwards [(MeasurePreserving.symm (pullEquiv i) hm).quasiMeasurePreserving.ae hx]
    with χ hχ
  have hc : pull i.toAddMonoidHom ((pullEquiv i).symm χ) = χ :=
    (pullEquiv i).apply_symm_apply _
  rw [change_evaluation, hc] at hχ
  exact hχ

end IET.Clock
end

module
public import IET.ClockSplit
public import Mathlib.LinearAlgebra.Basis.Prod

/-! # Coordinates adapted to the rank-at-most-one finite-clock kernel -/

@[expose] public section
noncomputable section
namespace IET.Clock
variable {G Δ Γ F : Type*} [AddCommGroup G] [AddCommGroup Δ]
    [AddCommGroup Γ] [AddCommGroup F]

theorem basis_subsingleton {ι : Type*} (B : Module.Basis ι ℤ F) (t : F →+ ℤ)
    (ht : ∀ x, t x = 0 → x = 0) : Subsingleton ι := by
  classical
  constructor
  intro i j
  by_contra hij
  have he : t (B i) • B j - t (B j) • B i = 0 := by
    apply ht
    rw [map_sub,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul,Int.cast_id,Int.cast_id,mul_comm,sub_self]
  have hc := congrArg (B.coord j) he
  simp [Module.Basis.coord_apply,Ne.symm hij] at hc
  exact B.ne_zero i (ht _ hc)

def Adapted {k : ℕ} (e : Δ ≃+ (Fin k → ℤ)) (p : Δ →+ Γ) :=
  ∀ x y, p x = 0 → p y = 0 → ∀ i j, e x i ≠ 0 → e y j ≠ 0 → i = j

theorem adapted_prod {l n : ℕ} (B : Module.Basis (Fin l) ℤ F) (A : Module.Basis (Fin n) ℤ Γ)
    (t : F →+ ℤ) (ht : ∀ x, t x = 0 → x = 0) (e : Δ ≃+ F × Γ) :
    ∃ (k : ℕ) (E : Δ ≃+ (Fin k → ℤ)), Adapted E (snd e) := by
  have := basis_subsingleton B t ht
  let q : Fin l ⊕ Fin n ≃ Fin (l+n) := finSumFinEquiv
  let D := (B.prod A).reindex q
  refine ⟨l+n,e.trans D.equivFun.toAddEquiv,?_⟩
  intro x y hx hy i j hi hj
  change (e x).2 = 0 at hx
  change (e y).2 = 0 at hy
  change D.equivFun (e x) i ≠ 0 at hi
  change D.equivFun (e y) j ≠ 0 at hj
  simp only [D,Module.Basis.equivFun_apply,Module.Basis.repr_reindex_apply] at hi hj
  apply q.symm.injective
  cases h₁ : q.symm i with
  | inr a => simp [h₁,Module.Basis.prod_repr_inr,hx] at hi
  | inl a =>
    cases h₂ : q.symm j with
    | inr b => simp [h₂,Module.Basis.prod_repr_inr,hy] at hj
    | inl b => exact congrArg Sum.inl (Subsingleton.elim _ _)

theorem adapted_exists [Module.Finite ℤ G] (h : ℕ → G →+ ℤ) :
    ∃ (k : ℕ) (e : Full h ≃+ (Fin k → ℤ)), Adapted e (drop h) := by
  have := finite_quotient (stable h)
  have := (stable_saturated h).torsionFree
  have := finite_quotient (exactRel h)
  have := (exact_saturated h).torsionFree
  obtain ⟨s,hs⟩ := section_exists (drop h) (drop_surjective h)
  let e := split (drop h) s hs
  have he : Function.Surjective (fst e) := by
    intro x
    exact ⟨e.symm (x,0),congrArg Prod.fst (e.apply_symm_apply _)⟩
  have : Module.Finite ℤ (drop h).ker := Module.Finite.of_surjective (fst e).toIntLinearMap he
  have : Module.IsTorsionFree ℤ (drop h).ker := by
    apply Module.IsTorsionFree.of_smul_eq_zero
    intro c x hx
    have he' : c • x.val = 0 := congrArg Subtype.val hx
    exact (smul_eq_zero.mp he').imp_right fun hh => Subtype.ext hh
  obtain ⟨t,ht⟩ := extension_exists h
  obtain ⟨_, B⟩ := (Module.basisOfFiniteTypeTorsionFree' : Σ n, Module.Basis (Fin n) ℤ (drop h).ker)
  obtain ⟨_, A⟩ := (Module.basisOfFiniteTypeTorsionFree' : Σ n, Module.Basis (Fin n) ℤ (Diffuse h))
  exact adapted_prod B A (t.comp (drop h).ker.subtype)
    (fun x hx => Subtype.ext (extension_separates ht x.val x.property hx)) e

end IET.Clock
end

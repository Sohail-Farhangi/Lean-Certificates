module

public import IET.VertexPath
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Cycles as the dual of the inverse-character quotient
The pairing is the ordinary bilinear dot product over the ground field.
The inverse character enters in the coboundary, not by conjugating that product.
-/

@[expose] public section

noncomputable section

namespace IET.Vertex

open IET.Endpoint

variable {ι F : Type*} [Field F]

/-- Coboundary vector of the single vertex of the alphabet. -/
def cob (q : ι → Fˣ) : ι → F := fun i ↦ (q i : F) - 1

def line (q : ι → Fˣ) : Submodule F (ι → F) := Submodule.span F {cob q}

abbrev Classes (q : ι → Fˣ) := (ι → F) ⧸ line q

theorem line_rank (q : ι → Fˣ) (hq : ∃ i, q i ≠ 1) :
    Module.finrank F (line q) = 1 := by
  apply finrank_span_singleton
  intro h
  obtain ⟨i,hi⟩ := hq
  exact hi (Units.ext (sub_eq_zero.mp (congrFun h i)))

/-- Translating both rows alters the cochain by a coboundary. -/
theorem class_shift (q : ι → Fˣ) (d : Data ι F) (t : F) :
    (line q).mkQ (cochain q (shift d t)) = (line q).mkQ (cochain q d) := by
  have he : cochain q (shift d t) = cochain q d - t • cob q := by
    funext i
    rw [cochain_shift]
    simp [cob, mul_comm]
  have hz : (line q).mkQ (cob q) = 0 :=
    Submodule.Quotient.mk_eq_zero _ |>.mpr (Submodule.mem_span_singleton_self _)
  rw [he, map_sub, map_smul, hz, smul_zero, sub_zero]

theorem class_well_defined {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    {q : ι → Fˣ} {d d' : Data ι F} {c e c' e' : F}
    (hd : Fits q d) (hd' : Fits q d') (h : Paths u v d c e) (h' : Paths u v d' c' e')
    (hy : cycle d' = cycle d) :
    (line q).mkQ (cochain q d') = (line q).mkQ (cochain q d) := by
  rw [(unique_up_to_constant hu hv hd hd' h h' hy).2, class_shift]

variable [Fintype ι]

def dotDual (F ι : Type*) [Field F] [Fintype ι] : (ι → F) ≃ₗ[F] Module.Dual F (ι → F) := by
  classical
  let t : (ι → F) →ₗ[F] Module.Dual F (ι → F) := dotProductBilin F F
  have hi : Function.Injective t := by
    intro x y h
    funext i
    have he : x ⬝ᵥ Pi.single i 1 = y ⬝ᵥ Pi.single i 1 :=
      LinearMap.congr_fun h (Pi.single i 1)
    simpa using he
  exact LinearEquiv.ofBijective t ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hi⟩

/-- The cycle space, expressed as an annihilator for the inverse character. -/
def Cycles (q : ι → Fˣ) : Submodule F (ι → F) :=
  (line q⁻¹).dualAnnihilator.comap (dotDual F ι).toLinearMap

theorem mem_cycles (q : ι → Fˣ) (y : ι → F) : y ∈ Cycles q ↔ Balanced q y := by
  have hc : dotDual F ι y (cob q⁻¹) = 0 ↔ Balanced q y := by
    change y ⬝ᵥ cob q⁻¹ = 0 ↔ _
    rw [dotProduct_comm]
    simp only [dotProduct, cob, Pi.inv_apply, sub_mul, one_mul, Finset.sum_sub_distrib,
      sub_eq_zero, Balanced, bottom]
    exact eq_comm
  rw [Cycles, Submodule.mem_comap, Submodule.mem_dualAnnihilator, ← hc]
  constructor
  · intro h
    exact h _ (Submodule.mem_span_singleton_self _)
  · intro h x hx
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hx
    change dotDual F ι y (c • cob q⁻¹) = 0
    rw [map_smul, h, smul_zero]

/-- Explicit linear identification of all cycles with the dual of the inverse
character quotient; not merely equality of dimensions. -/
def cycleEquiv (q : ι → Fˣ) :
    Cycles q ≃ₗ[F] Module.Dual F (Classes q⁻¹) :=
  ((dotDual F ι).ofSubmodule' (line q⁻¹).dualAnnihilator).trans
    (line q⁻¹).dualQuotEquivDualAnnihilator.symm

theorem cycleEquiv_mk (q : ι → Fˣ) (y : Cycles q) (x : ι → F) :
    cycleEquiv q y ((line q⁻¹).mkQ x) = (y : ι → F) ⬝ᵥ x := rfl

theorem dim_cycles (q : ι → Fˣ) (hq : ∃ i, q i ≠ 1) :
    Module.finrank F (Cycles q) + 1 = Fintype.card ι := by
  have hn : ∃ i, q⁻¹ i ≠ 1 := by
    obtain ⟨i,h⟩ := hq
    exact ⟨i, by simpa using h⟩
  rw [(cycleEquiv q).finrank_eq, Subspace.dual_finrank_eq, ← line_rank _ hn,
    Submodule.finrank_quotient_add_finrank, Module.finrank_pi]

/-- Every functional on the inverse-character quotient is represented by endpoint
data, uniquely after prescribing the initial vertex. -/
theorem realize_dual {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    (q : ι → Fˣ) (φ : Module.Dual F (Classes q⁻¹)) (c : F) :
    ∃! d : Data ι F, Fits q d ∧ (∃ e, Paths u v d c e) ∧
      ∀ x, φ ((line q⁻¹).mkQ x) = cycle d ⬝ᵥ x := by
  let y := (cycleEquiv q).symm φ
  have hy : Balanced q y := (mem_cycles q _).mp y.property
  obtain ⟨d,hd,hp,hc⟩ := realize hu hv hy c
  have hφ : ∀ x, φ ((line q⁻¹).mkQ x) = cycle d ⬝ᵥ x := by
    intro x
    rw [hc, ← cycleEquiv_mk, show cycleEquiv q y = φ from (cycleEquiv q).apply_symm_apply _]
  refine ⟨d, ⟨hd,⟨_,hp⟩,hφ⟩, ?_⟩
  rintro d' ⟨hd',⟨e',hp'⟩,hφ'⟩
  have hcy : cycle d' = cycle d := by
    apply (dotDual F ι).injective
    exact LinearMap.ext fun x ↦ (hφ' x).symm.trans (hφ x)
  simpa [shift] using (unique_up_to_constant hu hv hd hd' hp hp' hcy).2

end IET.Vertex

end

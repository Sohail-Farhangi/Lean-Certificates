module

public import IET.VertexPeriod
public import Mathlib.Tactic.FieldSimp

/-!
# Algebraic duality of the two period images
The discrete integration-by-parts identity comes from telescoping products of
vertex labels in the two orders. It supplies an explicit perfect pairing on the
images, avoiding any noncanonical identification of a space with its dual.
-/

@[expose] public section

noncomputable section

namespace IET.Vertex

open IET.Endpoint

variable {ι F : Type*} [Field F] {u v : List ι} {q : ι → Fˣ}

theorem local_skew {d d' : Data ι F} (hd : Fits q d) (hd' : Fits q⁻¹ d') (i : ι) :
    cycle d' i * cochain q d i + cycle d i * cochain q⁻¹ d' i =
      (d.R i * d'.R i - d.L i * d'.L i) - (d.r i * d'.r i - d.l i * d'.l i) := by
  have hR : d.R i = (q i : F) * (d.r i - d.l i) + d.L i :=
    (sub_eq_iff_eq_add.mp (hd i))
  have hR' : d'.R i = (q⁻¹ i : F) * (d'.r i - d'.l i) + d'.L i :=
    (sub_eq_iff_eq_add.mp (hd' i))
  simp only [cycle, cochain, hR, hR', Pi.inv_apply, Units.val_inv_eq_inv_val]
  have hn := (q i).ne_zero
  field_simp
  ring

variable [Fintype ι]

theorem endpoint_skew (hu : OrderList u) (hv : OrderList v) {d d' : Data ι F}
    {c e c' e' : F} (hd : Fits q d) (hd' : Fits q⁻¹ d') (h : Paths u v d c e)
    (h' : Paths u v d' c' e') :
    cycle d' ⬝ᵥ cochain q d + cycle d ⬝ᵥ cochain q⁻¹ d' = 0 := by
  let x := fun i ↦ d.R i * d'.R i - d.L i * d'.L i
  let y := fun i ↦ d.r i * d'.r i - d.l i * d'.l i
  have hx := path_end (path_combine h.1 h'.1 (· * ·)) x (fun _ ↦ rfl)
  have hy := path_end (path_combine h.2 h'.2 (· * ·)) y (fun _ ↦ rfl)
  rw [sum_order hu] at hx
  rw [sum_order hv] at hy
  rw [dotProduct, dotProduct, ← Finset.sum_add_distrib]
  simp_rw [local_skew hd hd']
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact add_left_cancel (hx.symm.trans hy)

/-- The inverse character may be written as p instead of q⁻¹, so both directions
can be used symmetrically without coercing the quotient spaces. -/
def dualAt (p q : ι → Fˣ) (h : q = p⁻¹) :
    Cycles q ≃ₗ[F] Module.Dual F (Classes p) := by
  have he : q⁻¹ = p := by rw [h, inv_inv]
  exact he ▸ cycleEquiv q

theorem dualAt_apply (p q : ι → Fˣ) (h : q = p⁻¹) (z : Cycles q) (x : ι → F) :
    dualAt p q h z ((line p).mkQ x) = z.val ⬝ᵥ x := by
  have he : p = q⁻¹ := by rw [h, inv_inv]
  subst p
  exact cycleEquiv_mk q z x

theorem period_skew (hu : OrderList u) (hv : OrderList v)
    (y : Cycles q) (z : Cycles q⁻¹) :
    dualAt q q⁻¹ rfl z (period hu hv q y) + cycleEquiv q y (period hu hv q⁻¹ z) = 0 := by
  obtain ⟨hd,hp,he⟩ := rep_spec hu hv y
  obtain ⟨hd',hp',he'⟩ := rep_spec hu hv z
  rw [period_eq hu hv y hd hp he, period_eq hu hv z hd' hp' he', dualAt_apply,
    cycleEquiv_mk, ← he, ← he']
  exact endpoint_skew hu hv hd hd' hp hp'

/-- A skew pair of linear maps in perfect duality has dually paired images.
The normalization is fixed by the displayed evaluation on representatives. -/
theorem paired_images {A B C D : Type*} [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup C] [Module F C]
    [AddCommGroup D] [Module F D] (f : A →ₗ[F] B) (g : C →ₗ[F] D)
    (e : A ≃ₗ[F] Module.Dual F D) (e' : C ≃ₗ[F] Module.Dual F B)
    (h : ∀ a c, e' c (f a) + e a (g c) = 0) :
    ∃ L : f.range ≃ₗ[F] Module.Dual F g.range,
      ∀ a c, L (f.rangeRestrict a) (g.rangeRestrict c) = e a (g c) := by
  let t : A →ₗ[F] Module.Dual F g.range := g.range.dualRestrict.comp e.toLinearMap
  have hs : Function.Surjective t := Subspace.dualRestrict_surjective.comp e.surjective
  have hk : f.ker = t.ker := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    constructor
    · intro hf
      apply LinearMap.ext
      rintro ⟨_,c,rfl⟩
      change e a (g c) = 0
      simpa only [hf, map_zero, zero_add] using h a c
    · intro ht
      apply (Module.forall_dual_apply_eq_zero_iff F (f a)).mp
      intro φ
      obtain ⟨c,rfl⟩ := e'.surjective φ
      have he : e a (g c) = 0 := LinearMap.congr_fun ht (g.rangeRestrict c)
      simpa only [he, add_zero] using h a c
  refine ⟨f.quotKerEquivRange.symm.trans ((Submodule.quotEquivOfEq _ _ hk).trans
    (t.quotKerEquivOfSurjective hs)), ?_⟩
  intro a c
  simp only [LinearEquiv.trans_apply]
  rw [show f.quotKerEquivRange.symm (f.rangeRestrict a) = f.ker.mkQ a from
    f.quotKerEquivRange_symm_apply_image a _]
  rfl

/-- The two middle quotients in Section 6 are dual. -/
theorem parabolic_pairing (hu : OrderList u) (hv : OrderList v) (q : ι → Fˣ) :
    ∃ L : (period hu hv q).range ≃ₗ[F] Module.Dual F (period hu hv q⁻¹).range,
      ∀ y z, L ((period hu hv q).rangeRestrict y) ((period hu hv q⁻¹).rangeRestrict z) =
        cycleEquiv q y (period hu hv q⁻¹ z) :=
  paired_images (period hu hv q) (period hu hv q⁻¹) (cycleEquiv q) (dualAt q q⁻¹ rfl)
    (period_skew hu hv)

end IET.Vertex

end

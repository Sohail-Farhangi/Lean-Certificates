module

public import IET.ClockFiltration

/-!
# The upper and lower terms for the dual representation

In (bar E)^* the moment against the inverted coboundary is an invariant
scalar. Its kernel is the cycle space. Thus the filtration has successive
terms: the zero-period cycles, the period image, and the scalar field.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F] [Fintype ι]

def moment (q : ι → Fˣ) : (ι → F) →ₗ[F] F := dotProductBilin F F (cob q⁻¹)

theorem moment_ker (q : ι → Fˣ) : (moment q).ker = Cycles q := by
  ext y
  rw [LinearMap.mem_ker,mem_cycles]
  change cob q⁻¹ ⬝ᵥ y = 0 ↔ _
  simp only [dotProduct,cob,Pi.inv_apply,sub_mul,one_mul,Finset.sum_sub_distrib,
    sub_eq_zero,Vertex.Balanced,Vertex.bottom]
  exact eq_comm

theorem moment_surj (q : ι → Fˣ) (hq : ∃ i, q i ≠ 1) : Function.Surjective (moment q) := by
  classical
  intro b
  obtain ⟨i,hi⟩ := hq
  have hc : cob q⁻¹ i ≠ 0 := sub_ne_zero.mpr fun h => hi (by
    have h' : q⁻¹ i = 1 := Units.ext h
    simpa using h')
  exact ⟨Pi.single i (b / cob q⁻¹ i), show cob q⁻¹ ⬝ᵥ Pi.single i (b / cob q⁻¹ i) = b by
    rw [dotProduct_single,mul_div_cancel₀ _ hc]⟩

def topLine (q : ι → Fˣ) (hq : ∃ i, q i ≠ 1) : ((ι → F) ⧸ Cycles q) ≃ₗ[F] F :=
  (Submodule.quotEquivOfEq _ _ (moment_ker q).symm).trans
    ((moment q).quotKerEquivOfSurjective (moment_surj q hq))

theorem topLine_mk (q : ι → Fˣ) (hq : ∃ i, q i ≠ 1) (x : ι → F) :
    topLine q hq ((Cycles q).mkQ x) = moment q x := rfl

variable [DecidableEq ι] {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (φ : Laurent Δ →+* F) (g : ι → Δ)

def Moves.reverse : (ι → F) ≃ₗ[F] (ι → F) :=
  ((dotDual F ι).trans (column (B φ (-g) w) (m.B_unit φ (-g))).symm.dualMap).trans
    (dotDual F ι).symm

theorem Moves.reverse_dot (x y : ι → F) :
    m.reverse φ g y ⬝ᵥ (B φ (-g) w *ᵥ x) = y ⬝ᵥ x := by
  change dotDual F ι (m.reverse φ g y) (column _ (m.B_unit φ (-g)) x) = dotDual F ι y x
  simp only [reverse,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]

theorem Moves.reverse_matrix (y : ι → F) :
    (B φ (-g) w)ᵀ *ᵥ m.reverse φ g y = y := by
  rw [Matrix.mulVec_transpose]
  funext i
  have h := m.reverse_dot φ g (Pi.single i 1) y
  rw [Matrix.dotProduct_mulVec] at h
  simpa using h

theorem Moves.reverse_cycles (y : Cycles (labels φ g)) :
    m.reverse φ g y.val = (m.cycles φ g y).val := by
  funext i
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (m.B_unit φ (-g)) (Pi.single i 1)
  have h := m.reverse_dot φ g x y.val
  rw [dotProduct_comm,dotProduct_comm y.val] at h
  have e := h.trans (dual_action (m.B_unit φ (-g)) (opposite_cob φ g w) y x).symm
  change (B φ (-g) w *ᵥ x) ⬝ᵥ _ = (B φ (-g) w *ᵥ x) ⬝ᵥ (m.cycles φ g y).val at e
  simpa [hx] using e

theorem Moves.moment (y : ι → F) :
    Slide.moment (labels φ (next g w)) (m.reverse φ g y) = Slide.moment (labels φ g) y := by
  change cob (labels φ (next g w))⁻¹ ⬝ᵥ _ = cob (labels φ g)⁻¹ ⬝ᵥ _
  rw [← opposite_cob,dotProduct_comm,m.reverse_dot,dotProduct_comm]

theorem Moves.maps_cycles :
    (Cycles (labels φ g)).map (m.reverse φ g).toLinearMap = Cycles (labels φ (next g w)) := by
  ext y
  obtain ⟨x,rfl⟩ := (m.reverse φ g).surjective y
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,← moment_ker,← moment_ker,
    LinearMap.mem_ker,LinearMap.mem_ker,m.moment]

def Moves.top :
    ((ι → F) ⧸ Cycles (labels φ g)) ≃ₗ[F] ((ι → F) ⧸ Cycles (labels φ (next g w))) :=
  Submodule.Quotient.equiv _ _ (m.reverse φ g) (m.maps_cycles φ g)

theorem Moves.top_trivial (hq : ∃ i, labels φ g i ≠ 1) (hq' : ∃ i, labels φ (next g w) i ≠ 1)
    (x : (ι → F) ⧸ Cycles (labels φ g)) :
    topLine _ hq' (m.top φ g x) = topLine _ hq x := by
  obtain ⟨y,rfl⟩ := (Cycles (labels φ g)).mkQ_surjective x
  exact m.moment φ g y

end IET.Slide

end

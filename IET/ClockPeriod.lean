module

public import IET.ClockMoves
public import IET.VertexPairing

/-!
# The naturality square for actual paths of elementary moves

The Laurent prefix action on the cochain quotient and the contragredient
action for inverted labels on the cycle space intertwine the two period maps.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F] [DecidableEq ι] [Fintype ι]

def column (M : Matrix ι ι F) (hM : IsUnit M) : (ι → F) ≃ₗ[F] (ι → F) :=
  LinearEquiv.ofBijective M.mulVecLin
    ⟨Matrix.mulVec_injective_iff_isUnit.mpr hM, Matrix.mulVec_surjective_iff_isUnit.mpr hM⟩

variable {q q' : ι → Fˣ} {M : Matrix ι ι F}

def classMap (hu : IsUnit M) (hB : M *ᵥ cob q = cob q') : Classes q ≃ₗ[F] Classes q' :=
  Submodule.Quotient.equiv (line q) (line q') (column M hu) (by
    rw [line,line,Submodule.map_span,Set.image_singleton]
    exact congrArg (fun x => Submodule.span F {x}) hB)

theorem classMap_mk (hu : IsUnit M) (hB : M *ᵥ cob q = cob q') (x : ι → F) :
    classMap hu hB ((line q).mkQ x) = (line q').mkQ (M *ᵥ x) := rfl

def dualAction (hu : IsUnit M) (hc : M *ᵥ cob q⁻¹ = cob q'⁻¹) : Cycles q ≃ₗ[F] Cycles q' :=
  ((cycleEquiv q).trans (classMap hu hc).symm.dualMap).trans (cycleEquiv q').symm

theorem dual_action (hu : IsUnit M) (hc : M *ᵥ cob q⁻¹ = cob q'⁻¹) (y : Cycles q)
    (x : ι → F) :
    (∑ i, (M *ᵥ x) i * (dualAction hu hc y).val i) = ∑ i, x i * y.val i := by
  change (M *ᵥ x) ⬝ᵥ _ = x ⬝ᵥ _
  rw [dotProduct_comm, dotProduct_comm x, ← cycleEquiv_mk, ← cycleEquiv_mk,
    ← classMap_mk hu hc]
  simp only [dualAction,LinearEquiv.trans_apply,LinearEquiv.apply_symm_apply,
    LinearEquiv.dualMap_apply,LinearEquiv.symm_apply_apply]

variable {u v u' v' : List ι} {w : ι → List ι}

theorem opposite_cob (φ : Laurent Δ →+* F) (g : ι → Δ) (w : ι → List ι) :
    B φ (-g) w *ᵥ cob (labels φ g)⁻¹ = cob (labels φ (next g w))⁻¹ := by
  simpa only [next_neg,labels_neg] using! B_cob φ (-g) w

variable (m : Moves u v u' v' w) (φ : Laurent Δ →+* F) (g : ι → Δ)

def Moves.classes : Classes (labels φ g) ≃ₗ[F] Classes (labels φ (next g w)) :=
  classMap (m.B_unit φ g) (B_cob φ g w)

def Moves.cycles : Cycles (labels φ g) ≃ₗ[F] Cycles (labels φ (next g w)) :=
  dualAction (m.B_unit φ (-g)) (opposite_cob φ g w)

theorem Transfer.cycle_map (P : Transfer φ g w u v u' v') {d : Data ι F}
    (h : Valid u v (labels φ g) d) {y : Cycles (labels φ g)} (hy : cycle d = y.val) :
    cycle (P.T d) = (m.cycles φ g y).val := by
  funext i
  obtain ⟨x,hx⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr (m.B_unit φ (-g)) (Pi.single i 1)
  have h₁ := P.dual d h x
  rw [hy] at h₁
  have h₂ := h₁.trans (dual_action (m.B_unit φ (-g)) (opposite_cob φ g w) y x).symm
  change (B φ (-g) w *ᵥ x) ⬝ᵥ cycle (P.T d) =
    (B φ (-g) w *ᵥ x) ⬝ᵥ (m.cycles φ g y).val at h₂
  simpa [hx] using h₂

theorem Moves.natural (hu : OrderList u) (hv : OrderList v) (hu' : OrderList u')
    (hv' : OrderList v') (y : Cycles (labels φ g)) :
    period hu' hv' (labels φ (next g w)) (m.cycles φ g y) =
    m.classes φ g (period hu hv (labels φ g) y) := by
  let P := (m.transfer φ g).some
  obtain ⟨hd,hp,hc⟩ := rep_spec hu hv y
  have h : Valid u v (labels φ g) (rep hu hv y) := ⟨hd,_,_,hp⟩
  obtain ⟨ht,c,e,htp⟩ := P.valid _ h
  rw [period_eq hu' hv' _ ht htp (P.cycle_map m φ g h hc), P.forward _ h,
    period_eq hu hv y hd hp hc]
  rfl

end IET.Slide

end

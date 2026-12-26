module

public import IET.ClockPeriod

/-!
# The two filtrations and their common middle factor

The maps below do not involve any choice of representatives in the ambient
space. The kernel has a Laurent matrix with coefficients in {0,1} in the
redundant vertex coordinates. In the middle, the maps induced on the quotient
of cycles by the kernel agree with the restrictions of the prefix action.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F] [DecidableEq ι] [Fintype ι]
  {u v u' v' : List ι} {w : ι → List ι} (m : Moves u v u' v' w)
  (φ : Laurent Δ →+* F) (g : ι → Δ)
  (hu : OrderList u) (hv : OrderList v) (hu' : OrderList u') (hv' : OrderList v')

theorem Moves.maps_ker :
    (period hu hv (labels φ g)).ker.map (m.cycles φ g).toLinearMap =
      (period hu' hv' (labels φ (next g w))).ker := by
  ext x
  obtain ⟨y,rfl⟩ := (m.cycles φ g).surjective x
  rw [Submodule.mem_map_equiv,LinearEquiv.symm_apply_apply,LinearMap.mem_ker,
    LinearMap.mem_ker,m.natural φ g hu hv hu' hv',map_eq_zero_iff _ (m.classes φ g).injective]

theorem Moves.maps_range :
    (period hu hv (labels φ g)).range.map (m.classes φ g).toLinearMap =
      (period hu' hv' (labels φ (next g w))).range := by
  ext x
  constructor
  · rintro ⟨_,⟨y,rfl⟩,rfl⟩
    exact ⟨_,m.natural φ g hu hv hu' hv' y⟩
  · rintro ⟨y,rfl⟩
    obtain ⟨z,rfl⟩ := (m.cycles φ g).surjective y
    exact ⟨_,⟨z,rfl⟩,(m.natural φ g hu hv hu' hv' z).symm⟩

def Moves.kernelMap :
    (period hu hv (labels φ g)).ker ≃ₗ[F] (period hu' hv' (labels φ (next g w))).ker :=
  (m.cycles φ g).ofSubmodules _ _ (m.maps_ker φ g hu hv hu' hv')

def Moves.middle :
    (period hu hv (labels φ g)).range ≃ₗ[F] (period hu' hv' (labels φ (next g w))).range :=
  (m.classes φ g).ofSubmodules _ _ (m.maps_range φ g hu hv hu' hv')

def Moves.middleQuot :
    (Cycles (labels φ g) ⧸ (period hu hv (labels φ g)).ker) ≃ₗ[F]
      (Cycles (labels φ (next g w)) ⧸ (period hu' hv' (labels φ (next g w))).ker) :=
  Submodule.Quotient.equiv _ _ (m.cycles φ g) (m.maps_ker φ g hu hv hu' hv')

def Moves.coker :
    (Classes (labels φ g) ⧸ (period hu hv (labels φ g)).range) ≃ₗ[F]
      (Classes (labels φ (next g w)) ⧸ (period hu' hv' (labels φ (next g w))).range) :=
  Submodule.Quotient.equiv _ _ (m.classes φ g) (m.maps_range φ g hu hv hu' hv')

theorem Moves.middle_apply (y : Cycles (labels φ g)) :
    m.middle φ g hu hv hu' hv' ((period hu hv (labels φ g)).rangeRestrict y) =
    (period hu' hv' (labels φ (next g w))).rangeRestrict (m.cycles φ g y) :=
  Subtype.ext (m.natural φ g hu hv hu' hv' y).symm

theorem Moves.middle_agrees (x : Cycles (labels φ g) ⧸ (period hu hv (labels φ g)).ker) :
    m.middle φ g hu hv hu' hv' ((period hu hv (labels φ g)).quotKerEquivRange x) =
    (period hu' hv' (labels φ (next g w))).quotKerEquivRange
      (m.middleQuot φ g hu hv hu' hv' x) := by
  obtain ⟨y,rfl⟩ := (period hu hv (labels φ g)).ker.mkQ_surjective x
  exact m.middle_apply φ g hu hv hu' hv' y

theorem Moves.kernel_matrix (hq : ∃ i, labels φ g i ≠ 1)
    (hq' : ∃ i, labels φ (next g w) i ≠ 1) :
    ∃ A : Matrix (ι × Bool) (ι × Bool) (Laurent Δ),
      (∀ i j v, (A i j).coeff v ∈ ({0,1} : Set ℂ)) ∧
      ∀ y, (A.map φ) *ᵥ coordinates hu hv hq y =
        coordinates hu' hv' hq' (m.kernelMap φ g hu hv hu' hv' y) := by
  let P := (m.transfer φ g).some
  obtain ⟨A,hA,ha⟩ := P.rows.matrix φ (by rintro c ⟨x,rfl⟩; exact ⟨x.toAdd,rfl⟩)
  refine ⟨A,hA,?_⟩
  intro y
  obtain ⟨hd,hc⟩ := vertices_spec hu hv y
  obtain ⟨hd',hc'⟩ := vertices_spec hu' hv' (m.kernelMap φ g hu hv hu' hv' y)
  have he := homogeneous_unique hu' hv' hq' hd' (P.homogeneous _ hd)
    ((P.cycle_map m φ g (valid_of_homogeneous hd) hc).trans hc'.symm)
  exact (ha _ hd).trans (congrArg topValue he)

end IET.Slide

end

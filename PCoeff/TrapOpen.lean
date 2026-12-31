module

public import PCoeff.PacketRepresent
public import PCoeff.AngleEqual
public import PCoeff.AngleLimit
public import PCoeff.IncidenceRect
public import PCoeff.IncidenceSieve

/-! # The open events detecting failures of the future tests -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial Radial.Plant PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
open Thread Thread.Wings Peak PMix.Lineage Tape
variable {p n m : ℕ} {π : Equiv.Perm (Fin (p+2))} {S : Shining π}
  {x y z v f τ : Space (p+2)} {s t u a c d D R M δ K L T : ℝ} {i j : Fin (p+2)}

open Incidence
namespace Bridge
variable (Z : Shaft S) (W : Wings S K L T n) {ε : ℝ}
  {X Y : Set (Space (p+2))} {μ ν : Measure (Space (p+2))}

open PMix.Wedge
variable {q : Box S} {v₀ w₀ : Row S.base.dim} {j e : ℕ}

open PMix.Window.Gate
open Real (exp)
variable {H : ℤ → Box S} {β : ℝ}

variable {Z : Shaft S} {W : Wings S K L T n} {C : ℝ} (Q : Aligned Z W m u)
  (P : Representatives W C j)


def watch (S : Shining π) (v : Row S.base.dim) :=
  {x | |reduced S x ⬝ᵥ v| < 5*coeff S}

def failAt (q : Box S) (v : Row S.base.dim) (T : ℝ) (j : ℕ) :=
  {y | |normalMap S q (unit v) y| < thickness T j}

def event (q : Box S) (P : Representatives W C j) (c : ℝ) :=
  ⋃ i ∈ (Finset.univ : Finset P.Idx), ⋃ v ∈ tests W (P.path i) c j,
    (P.box i ∩ watch S v) ×ˢ failAt q v T j

theorem watch_open (v : Row S.base.dim) : IsOpen (watch S v) := by
  let F : Space (p+2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ (Suspend.row S.row x ᵥ* S.base.inc) ⬝ᵥ v
      map_add' := by intros; rw [map_add,add_vecMul,add_dotProduct]
      map_smul' := by intros; rw [map_smul,smul_vecMul,smul_dotProduct,RingHom.id_apply] }
  exact isOpen_lt F.continuous_of_finiteDimensional.abs continuous_const

theorem fail_open (q : Box S) (v : Row S.base.dim) (T : ℝ) (j : ℕ) :
    IsOpen (failAt q v T j) :=
  isOpen_lt (normalMap S q (unit v)).continuous.abs continuous_const

theorem event_open (q : Box S) (P : Representatives W C j) (c : ℝ) :
    IsOpen (event q P c) :=
  isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦ isOpen_iUnion fun _ ↦
    ((P.opens i).inter (watch_open _)).prod (fail_open _ _ _ _)

end Bridge

end Mosaic

end PMix.Fixed

module

public import PCoeff.MosaicTarget
public import PCoeff.IncidenceSupply

/-! # Bilinear kernels for the central equation -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Mosaic
open PMix.Rauzy Suspend Edge PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Matrix Classical
open Return Radial PMix.SectionMap PMix.Marker PMix.Fixed.Pencil
variable {k n m : ℕ} {r p : Rows (Fin k)} {A J l b q : List (Arrow (Fin k))}
  {x y z v f τ : Space k} {s t u a c d D R M δ : ℝ} {i j w o : Fin k}
  {U V : List (Fin k)} {H : Block p A J 1}

variable (C : Return.Cut p A J) (hs : Standard p) (hb : Bent p) (hw : Swept p A)

namespace Bridge
variable {I : Marks p} (Z : Bridge p A J I)

open Incidence


def bilinear (f : Space k → Space k → ℝ)
    (hl : ∀ x y z, f (x+y) z = f x z + f y z)
    (hm : ∀ (c : ℝ) x z, f (c • x) z = c • f x z)
    (hr : ∀ x y z, f x (y+z) = f x y + f x z)
    (hn : ∀ (c : ℝ) x z, f x (c • z) = c • f x z) : Kernel k :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap.comp
    (LinearMap.mk₂ ℝ f hl hm hr hn))

def baseForm : Kernel k := bilinear (fun x y ↦ row p (Z.suspended y) ⬝ᵥ Z.head x)
  (by intros; rw [head,mulVec_add,dotProduct_add]; rfl)
  (by intros; rw [head,mulVec_smul,dotProduct_smul]; rfl)
  (by intros; rw [suspended,map_add,map_add,add_dotProduct]; rfl)
  (by intros; rw [suspended,map_smul,map_smul,smul_dotProduct]; rfl)

def gain : Kernel k := bilinear
    (fun x y ↦ 2 * period p I.b (Z.head x) * row p (Z.suspended y) I.b)
  (by intros; simp only [head,mulVec_add,period,position_add]; ring)
  (by intros; simp only [head,mulVec_smul,period,position_smul,smul_eq_mul]; ring)
  (by intros; simp only [suspended,map_add,Pi.add_apply,mul_add])
  (by intros; simp only [suspended,map_smul,Pi.smul_apply,smul_eq_mul]; ring)

end Bridge

end Mosaic

end PMix.Fixed

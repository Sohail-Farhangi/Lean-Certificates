module

public import PCoeff.FabricPoints

/-! # The interior coordinates, vertical gluing, and horizontal motion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Fabric
open PMix.Rauzy PMix.Sectors PMix.Zip Suspend
variable {k : ℕ} {p : Rows (Fin k)} {i j : Fin k} {x z : Fin k → ℝ}
  {d g t u y : ℝ} {A : List (Fin k)}

namespace Sheet
variable (B : Sheet k)

theorem basePoint_eq (p : Ico 0 B.W) : basePoint (B:=B) p.val = p := by
  simp [basePoint,p.property]

theorem put_top (p : Strip B.w) (y : ℝ) :
    B.put (B.top p).val y =
      (RoofMap.realize (R := B.upMap) (Equiv.refl B.Points)).put p y := by
  rw [put,basePoint_eq,Equiv.symm_apply_apply]

theorem put_inside (p : B.Points) :
    B.put (B.top p.val.1).val p.val.2 = p := by
  rw [B.put_top]
  exact RoofMap.realize_put (Equiv.refl B.Points) p

theorem put_over (p : Strip B.w) (y : ℝ) :
    B.put (B.top p).val (B.r p.val.1+y) = B.put (B.bottom p).val y := by
  rw [← B.enter,B.put_top,B.put_top]
  exact RoofMap.Drawing.cross _ p y

theorem coords {i : Fin k} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    B.put (B.L i+x) y = (⟨(⟨(i,x),hx⟩,y),hy⟩ : B.Points) :=
  B.put_inside (⟨(⟨(i,x),hx⟩,y),hy⟩ : B.Points)

theorem on_tile {i : Fin k} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    B.read (B.put (B.L i+x) y) = (B.L i+x,y) := by
  rw [B.coords hx hy]
  rfl

theorem over {i : Fin k} {x : ℝ} (hx : x ∈ Ico 0 (B.w i)) (y : ℝ) :
    B.put (B.L i+x) (B.r i+y) = B.put (B.R i+x) y :=
  B.put_over ⟨(i,x),hx⟩ y

def lay (p : Strip B.r) (x : ℝ) : B.Points :=
  (RoofMap.realize B.swap).put p x

theorem lay_in (p : Strip B.r) {x : ℝ} (hx : x ∈ Ico 0 (B.w p.val.1)) :
    B.lay p x = B.put (B.L p.val.1+x) p.val.2 := by
  rw [B.coords hx p.property]
  exact RoofMap.realize_put B.swap (⟨(p,x),hx⟩ : B.acrossMap.Phase)

theorem pass (p : Strip B.r) (x : ℝ) :
    B.lay p (B.w p.val.1+x) = B.lay (B.glue p) x :=
  RoofMap.Drawing.cross _ _ _

theorem along_lay (p : Strip B.r) (x t : ℝ) :
    B.H.move t (B.lay p x) = B.lay p (x+t) :=
  RoofMap.Drawing.on_put _ _ _ _

theorem along {i : Fin k} {x y t : ℝ}
    (hx : x ∈ Ico 0 (B.w i)) (ht : x + t ∈ Ico 0 (B.w i))
    (hy : y ∈ Ico 0 (B.r i)) :
    B.H.move t (B.put (B.L i+x) y) = B.put (B.L i+(x+t)) y := by
  let p : Strip B.r := ⟨(i,y),hy⟩
  have hh := B.along_lay p x t
  rw [B.lay_in p hx,B.lay_in p ht] at hh
  exact hh


end Sheet

end Fabric

end PMix.Fixed

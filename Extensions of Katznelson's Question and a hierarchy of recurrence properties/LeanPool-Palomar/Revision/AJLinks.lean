module
public import Revision.AJLink

/-! Equation (21.4) and its cross-term version with the original variable. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock
open scoped BoundedContinuousFunction ComplexConjugate
namespace Joining
variable {Z : Process} {J : Law Z}

theorem link (h : Moments J) (w v : Word Z) :
    Linked w.x (J.cyl w).vec v.x (J.cyl v).vec := J.ip_limit h w v

theorem equation21_4 (h : Moments J) (w v : Word Z) (i j : ℤ) :
    Linked (fun n => w.x (n+i)) (J.U (b i) (J.cyl w).vec)
      (fun n => v.x (n+j)) (J.U (b j) (J.cyl v).vec) := by
  have hh := link h (w.move 0 i) (v.move 0 j)
  have e (w : Word Z) (i : ℤ) : (w.move 0 i).x = fun n => w.x (n+i) :=
    funext fun _ => Word.x_translate _ _ _
  rwa [e,e,J.moved,J.moved] at hh

theorem link_const (h : Moments J) (w : Word Z) (y : Signal Z) :
    Linked w.x (J.cyl w).vec (fun _ => y.vec) (J.copy 0 y.vec) := by
  have hh := link h w [(0,y)]
  have e : Word.x [(0,y)] = fun _ => y.vec := funext fun _ => Law.fixed_eval y _
  rwa [e,J.fixed] at hh

theorem link_shifted (h : Moments J) (w : Word Z) (α : Weight) :
    Linked (fun n => α.avg (fun k => w.x (n+k))) (α.avg (fun k => J.U (b k) (J.cyl w).vec))
      (fun _ => α.avg w.x) (J.copy 0 (α.avg w.x)) := by
  have e : J.copy 0 (α.avg w.x) = α.avg (fun j => J.copy 0 (w.x j)) := by
    simp only [Weight.avg,map_sum,map_smul]
  rw [e]
  apply Linked.avg (x:=fun i n => w.x (n+i))
  intro i
  apply Linked.symm
  apply Linked.avg (x:=fun j _ => w.x j)
  intro j
  have hh := (link_const h (w.move 0 i) (Word.raw w j)).symm
  have h' : (w.move 0 i).x = fun n => w.x (n+i) := funext fun _ => Word.x_translate _ _ _
  rw [h',J.moved] at hh
  exact hh

theorem link_both (h : Moments J) (w : Word Z) (α : Weight) :
    Linked (fun n => α.avg (fun k => w.x (n+k))) (α.avg (fun k => J.U (b k) (J.cyl w).vec))
      (fun n => α.avg (fun k => w.x (n+k))) (α.avg (fun k => J.U (b k) (J.cyl w).vec)) := by
  apply Linked.avg (x:=fun i n => w.x (n+i))
  intro i
  apply Linked.symm
  exact Linked.avg (x:=fun i n => w.x (n+i)) _ (fun j => equation21_4 h w w j i)

theorem link_copy (J : Law Z) (a : Space Z) :
    Linked (fun _ => a) (J.copy 0 a) (fun _ => a) (J.copy 0 a) := by
  simp only [Linked,Weight.avg_const,(J.copy 0).inner_map_map]
  exact tendsto_const_nhds

end Joining

end Katznelson.Lifting.Averaging
end

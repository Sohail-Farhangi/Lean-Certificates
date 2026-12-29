module
public import Covers.Active

/-! The signed low translation reads the relevant bit on a pure state. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Device
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin

variable {S : Set Profile} (D : Device S)

open Charts (quarter)

theorem lone_quiet (i t : ℕ) : quiet (lone i t) := fun j hj =>
  ite_eq_right (fun hh => by have := hh.2; omega)

theorem read_lone (i t : ℕ) (d : Dial) :
    (D.read t (lone i t+d)).1 =
      Answer.change t (if t = i then -1 else 0) 0 (D.read t d).1 ∧
    (D.read t (lone i t+d)).2 = (D.read t d).2 := by
  by_cases h : t = i
  · subst t
    simp [read,front,lone,raw,Stages.assemble,Answer.change,Interval.bud_zero]
  simp [read,front,lone,h]

theorem exact_lag (i : ℕ) (x : D.X)
    (h : (prob (D.row x i)).mass (Answer.test (i,false)) = 0) :
    let y := (D.L.ray (i+1) (lone i)).home x
    (D.eye y).1 = (D.eye x).1 ∧ (D.eye y).2 = quarter⁻¹ * (D.eye x).2 := by
  have hb : FiniteAt (i+1) (lone i) := (tape D.P D.A).bound i
  have ht := (D.same x hb (lone_quiet i)).1
  have hh := Interval.lagRead (i:=i) ht (fun t => (D.read_lone i t _).1)
    (fun t => (D.read_lone i t _).2) h
  rw [D.seen x hb (lone_quiet i)] at hh
  exact hh

end Katznelson.Eleven.Device
end

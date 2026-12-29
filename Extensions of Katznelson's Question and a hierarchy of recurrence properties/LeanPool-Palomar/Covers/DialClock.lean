module
public import Covers.BPM

/-! The clock runs simultaneously with the base and commutes with every test time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)

abbrev Clock := ZMod 11
scoped instance clockTop : TopologicalSpace Clock := ⊥
scoped instance clockDisc : DiscreteTopology Clock := ⟨rfl⟩
scoped instance clockMeas : MeasurableSpace Clock := borel _
scoped instance clockBorel : BorelSpace Clock := ⟨rfl⟩
abbrev name (v : Clock) : Index := ⟨v.val,ZMod.val_lt v⟩

def tick : System Clock where
  run n v := n + v
  zero _ := by simp
  add n m v := by simp only [Int.cast_add,add_assoc]
  cont _ := continuous_of_discreteTopology

theorem turn_to (v : Clock) (i : Index) : ∃ j : Fin 11, name (tick j.val v) = i := by
  let u : Clock := i.val - v
  refine ⟨name u,?_⟩
  have h : tick (name u).val v = (i.val:Clock) := by
    change (((u.val:ℤ):Clock)+v) = _
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]; exact sub_add_cancel _ _
  rw [h]
  exact Fin.ext (by simp [ZMod.val_natCast,Nat.mod_eq_of_lt i.isLt])

theorem on_time {n : ℤ} (h : 11 ∣ n) (v : Clock) : tick n v = v := by
  obtain ⟨m,rfl⟩ := h
  change ((↑((11:ℤ)*m):Clock)+v) = v
  rw [Int.cast_mul,show ((↑(11:ℤ)):Clock) = 0 by decide,zero_mul,zero_add]

abbrev flow := Paper.action B.T.home
abbrev Room (D : Device S) := D.X × Clock
abbrev time := B.flow.prod tick

theorem travel (x : D.X) (n : ℤ) : B.flow n x = (B.T ^ n).home x := rfl
theorem beat_at (x : D.X) (n : ℕ) : B.flow n x = (B.T ^ n).home x := by
  rw [travel,zpow_natCast]

theorem both (n : ℤ) (x : Room D) :
    B.time n x = (B.flow n x.1,tick n x.2) := rfl

end Katznelson.Eleven.Tempo
end

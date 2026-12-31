module

public import PMix.BundleStack

/-! # Measurability of the horizontal seam permutation in both directions -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Figure
open PMix.Rauzy PMix.Sectors PMix.RoofMap Set MeasureTheory Filter
open scoped Matrix Topology Fin.CommRing
variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

namespace Canopy
variable [NeZero n] (M : Canopy Ω n)

abbrev rcode (u : Ω) : Strip (M.r u) → Fin (n+1) × ℝ := Subtype.val

open Board
variable (p : ∀ u, Strip (M.r u))

theorem merged (b : Bool) (h : Coded M.rcode p) :
    Measurable (fun u ↦ (((M.gear u).board.stack b).symm (p u)).val) := by
  simp only [M.merge_eq]
  exact M.merge_meas b (p := fun u ↦ (p u).val) h

theorem glued (h : Coded M.rcode p) :
    Coded M.rcode (fun u ↦ (M.gear u).board.glue (p u)) := by
  let q u := (((M.gear u).board.stack false).symm (p u)).val
  have hm : Measurable q := M.merged p false h
  let y u := (q u).2 - (M.gear u).board.low ((q u).1+1)
  have hy : Measurable y := hm.snd.sub
    (along M.lows ((measurable_of_countable (fun i : Fin n ↦ i+1)).comp hm.fst))
  let j u := if y u < 0 then (q u).1+1 else (q u).1-1
  have hj : Measurable j := Measurable.ite (measurableSet_lt hy measurable_const)
    ((measurable_of_countable (fun i : Fin n ↦ i+1)).comp hm.fst)
    ((measurable_of_countable (fun i : Fin n ↦ i-1)).comp hm.fst)
  exact M.split_meas true (hj.prodMk ((along M.lows hj).add hy))

theorem unglued (h : Coded M.rcode p) :
    Coded M.rcode (fun u ↦ (M.gear u).board.glue.symm (p u)) := by
  let q u := (((M.gear u).board.stack true).symm (p u)).val
  have hm : Measurable q := M.merged p true h
  let y u := (q u).2 - (M.gear u).board.low (q u).1
  have hy : Measurable y := hm.snd.sub (along M.lows hm.fst)
  let j u := if y u < 0 then (q u).1-1 else (q u).1+1
  have hj : Measurable j := Measurable.ite (measurableSet_lt hy measurable_const)
    ((measurable_of_countable (fun i : Fin n ↦ i-1)).comp hm.fst)
    ((measurable_of_countable (fun i : Fin n ↦ i+1)).comp hm.fst)
  have hk := (measurable_of_countable (fun i : Fin n ↦ i+1)).comp hj
  exact M.split_meas false (hj.prodMk ((along M.lows hk).add hy))

end Canopy
end PMix.Reversal.Figure

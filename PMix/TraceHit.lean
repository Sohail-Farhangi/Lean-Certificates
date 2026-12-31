module

public import PMix.ObservationDiagonal
public import PMix.TileShift

/-! # Propagating a countable set of offsets to almost all pairs -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

theorem change_vertical (t : ℝ) (p : C.Pair) :
    C.dy (C.V.together.move t p) - C.dy p ∈ K := by
  convert K.sub_mem (C.v_jump t p.2).2 (C.v_jump t p.1).2 using 1
  change ((C.read (C.V.move t p.2)).2 - (C.read (C.V.move t p.1)).2) -
    ((C.read p.2).2 - (C.read p.1).2) = _
  ring

theorem heights_from_hit [Countable K] (he : C.VErgodic ν)
    {Z : Set ℝ} (hz : Z.Countable) (hh : ∃ᶠ p in ae ν, C.dy p ∈ Z) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  let D := ⋃ a : K, (fun t : ℝ ↦ t + a.val) '' Z
  have hD : D.Countable := countable_iUnion fun _ ↦ hz.image _
  have hadd {u v : ℝ} (h : v-u ∈ K) (hu : u ∈ D) : v ∈ D := by
    obtain ⟨a,x,hx,rfl⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨v-x,by convert K.add_mem h a.property using 1; ring⟩,x,hx,
      add_sub_cancel _ _⟩
  have hm : MeasurableSet (C.dy ⁻¹' D) := hD.measurableSet.preimage C.mdy
  refine ⟨D,hD,?_⟩
  have hv (t : ℝ) : Prod.map (C.V.move t) (C.V.move t) ⁻¹' (C.dy ⁻¹' D) =ᵐ[ν]
      C.dy ⁻¹' D := by
    refine Eventually.of_forall fun p ↦ propext ?_
    change C.dy (C.V.together.move t p) ∈ D ↔ C.dy p ∈ D
    exact ⟨hadd (by rw [← neg_sub]; exact K.neg_mem (C.change_vertical t p)),
      hadd (C.change_vertical t p)⟩
  rcases he _ hm.nullMeasurableSet hv with h | h
  · exact h
  exact False.elim (hh (h.mono fun p hp h₀ ↦ hp
    (mem_iUnion.mpr ⟨0,_,h₀,add_zero _⟩)))

end PMix.Sectors.Board.Rows

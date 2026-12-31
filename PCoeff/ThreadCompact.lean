module

public import PCoeff.ThreadPatch

/-! # The allowed rays form a compact space -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial.Plant LocalTest
variable {α ι : Type} {f : ι → Bundle α} {Y : ℤ → Bundle α}
  {ω : ℕ → ι} {i : ℤ} {m : ℕ} {b : Bool}

variable [TopologicalSpace ι] [DiscreteTopology ι]

theorem same_segment (ω : ℕ → ι) (j n : ℕ) :
    ∀ᶠ v in 𝓝 ω, segment v j n = segment ω j n := by
  induction n with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ n ih =>
    have he : ∀ᶠ v in 𝓝 ω, v (j+n) = ω (j+n) :=
      (continuous_apply (j+n) |>.tendsto ω).eventually
        (show ∀ᶠ y in 𝓝 (ω (j+n)), y = ω (j+n) by rw [nhds_discrete]; exact rfl)
    filter_upwards [ih,he] with v h h'
    rw [segment_add,segment_add ω,h]
    simp [Window.segment,word,h']

theorem compact [Fintype ι] (E : ℕ → List ι → Prop) (b : Bool) (N : ℕ) :
    IsCompact {ω | Clear E b N ω} := by
  apply IsClosed.isCompact
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro ω hω
  change ¬ Clear E b N ω at hω
  unfold Clear at hω
  push Not at hω
  obtain ⟨n,hn,j,hj⟩ := hω
  filter_upwards [same_segment ω j n] with v hv
  intro he
  exact hj (hv ▸ he n hn j)

end Thread

end PMix.Fixed

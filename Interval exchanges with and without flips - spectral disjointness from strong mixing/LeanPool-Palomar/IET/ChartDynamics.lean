module
public import IET.ChartArrow
public import IET.LocalSpace

/-! # Keeping finite Rauzy instructions in the limit -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
open Compress Step
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι]
    {L P : Layout ι} {C : Base} {r : ι → ℝ}

open IET.Boundary Mixing
variable {σ : Measure Frequency} {m c : ℝ}


variable {N : ℕ}


namespace Dynamics

abbrev X (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency) (m c : ℝ) (N : ℕ) :=
  PathSpace T ι σ m c N

abbrev shift : X T ι σ m c N ≃ₜ X T ι σ m c N := Orbit.shift (marked (relation T ι σ m c N))

def state (x : X T ι σ m c N) := (x.val 0).1
def label (x : X T ι σ m c N) := (x.val 1).2

theorem edge (x : X T ι σ m c N) : Link (state x) (label x) (state (shift x)) :=
  x.property 0

def base (x : X T ι σ m c N) := (state x).L.base (label x).letter
def arrow (x : X T ι σ m c N) :
    Induction (state x).L (state (shift x)).L (base x) := (edge x).arrow

theorem continuous_state : Continuous (state (T:=T) (ι:=ι) (σ:=σ) (m:=m) (c:=c) (N:=N)) :=
  (continuous_apply (0:ℤ) |>.comp continuous_subtype_val).fst

theorem continuous_label : Continuous (label (T:=T) (ι:=ι) (σ:=σ) (m:=m) (c:=c) (N:=N)) :=
  (continuous_apply (1:ℤ) |>.comp continuous_subtype_val).snd

theorem continuous_width (i : ι) :
    Continuous fun x : X T ι σ m c N => (state x).L.w i :=
  (continuous_apply i).comp (State.continuous_w.comp continuous_state)

theorem continuous_roof (i : ι) :
    Continuous fun x : X T ι σ m c N => (state x).r i :=
  (continuous_apply i).comp (State.continuous_r.comp continuous_state)

theorem continuous_law :
    Continuous fun x : X T ι σ m c N => (state x).ν :=
  State.continuous_ν.comp continuous_state

theorem continuous_scale :
    Continuous fun x : X T ι σ m c N => (base x).a := by
  rw [continuous_iff_continuousAt]
  intro x
  have hl : ∀ᶠ z in 𝓝 x, label z = label x :=
    (continuous_label.tendsto x).eventually (show ∀ᶠ a in 𝓝 (label x), a = label x by simp [nhds_discrete])
  exact ((continuous_width (label x).letter).tendsto x).congr' (hl.mono fun z hz => by
    change (state z).L.w (label x).letter = (state z).L.w (label z).letter
    rw [hz])

theorem bounds (T : ℝ → ℝ) (ι : Type) [Fintype ι] (σ : Measure Frequency) (m : ℝ) (N : ℕ)
    (hc : 0 < c) (hι : 2 ≤ Fintype.card ι) :
    ∃ δ H : ℝ, 0 < δ ∧ 0 ≤ H ∧ ∀ x : X T ι σ m c N,
      (∀ i, δ ≤ (state x).L.w i ∧ (state x).r i ≤ H) ∧ (base x).a ≤ 1-δ := by
  have := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card ι from hι)
  obtain ⟨δ,hδ,hw⟩ := uniform_width T ι m hc
  obtain ⟨H,hH⟩ := uniform_roof T ι m hc
  refine ⟨δ,max H 0,hδ,le_max_right _ _,?_⟩
  intro x
  let p := state x
  have hh := hw _ _ p.minimal p.volume p.lower
  refine ⟨fun i => ⟨hh _, (hH _ _ p.minimal p.volume p.lower i).trans (le_max_left _ _)⟩, ?_⟩
  let i := (label x).letter
  obtain ⟨j,hj⟩ := exists_ne i
  change p.L.w i ≤ 1 - δ
  rcases Layout.separate (L := p.L) hj with h|h <;>
    linarith [(p.L.domain i).1,(p.L.domain i).2,(p.L.domain j).1,(p.L.domain j).2,hh j]

theorem compact (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f) (hc : 0 < c) :
    CompactSpace (X T ι σ m c N) := by
  have : Fact (0 < c) := ⟨hc⟩
  exact isCompact_iff_compactSpace.mp (Orbit.closed _
    (marked.closed (relation T ι σ m c N) (Link.closed ht hl))).isCompact

theorem metrizable : TopologicalSpace.MetrizableSpace (X T ι σ m c N) := by
  let _ : MetricSpace (State T ι σ m c) := TopologicalSpace.metrizableSpaceMetric _
  let _ : MetricSpace (Label ι N) := TopologicalSpace.metrizableSpaceMetric _
  exact Topology.IsEmbedding.subtypeVal.metrizableSpace

end Dynamics
end
end IET.Chart

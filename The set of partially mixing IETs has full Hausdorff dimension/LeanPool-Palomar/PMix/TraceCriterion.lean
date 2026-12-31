module

public import PMix.TraceHit
public import PMix.TraceCatalog

/-! # A shared continuous vertical trace forces countable height differences -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Trace

theorem heights_from_trace [Countable K] (he : C.VErgodic ν)
    {ι α : Type*} [Countable ι] [TopologicalSpace α] [T1Space α]
    {G : ι → ℝ → α} {F : C.Points → ℝ → α}
    (h : ∀ᵐ p ∂ν, Fits G F (fun x ↦ (C.read x).2) p.1 ∧
      Fits G F (fun x ↦ (C.read x).2) p.2 ∧ F p.1 = F p.2 ∧ Continuous (F p.1))
    (hne : ∃ᶠ p in ae ν, ∃ s t, s < t ∧ F p.1 s ≠ F p.1 t) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ p ∂ν, C.dy p ∈ D := by
  refine C.heights_from_hit he (offsets_countable G) ?_
  refine (hne.and_eventually h).mono ?_
  rintro p ⟨⟨s,t,hs,ht⟩,hp,hq,heq,hc⟩
  exact same (h := fun x : C.Points ↦ (C.read x).2) (x := p.1) (y := p.2) hp hq heq hc hs ht

end PMix.Sectors.Board.Rows

module
public import IET.ChartAccelerate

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

abbrev Op (ι : Type) := ι × ι × Bool × Bool

namespace Op
variable (p : Op ι)

def win := p.1
def lose := p.2.1
def left := p.2.2.1
def above := p.2.2.2

def mark (L : Layout ι) :=
  Ends p.left (L.x (if p.above then p.win else p.lose))
      (L.w (if p.above then p.win else p.lose)) ∧
    Ends p.left (L.y (if p.above then p.lose else p.win))
      (L.w (if p.above then p.lose else p.win))

def valid (L : Layout ι) := p.mark L ∧ L.w p.lose < L.w p.win

def base (h : p.valid L) := subbase L p.left p.win p.lose h.2

def pair (h : p.valid L) : Σ P : Layout ι, Induction L P (p.base h) := by
  have he := h.1
  unfold mark at he
  by_cases ht : p.above = true
  · simp only [ht,ite_true] at he
    exact ⟨_,top_step h.2 he.1 he.2⟩
  simp only [ite_eq_right ht] at he
  exact ⟨_,bot_step h.2 he.1 he.2⟩

theorem strict {T : ℝ → ℝ} (h : Minimal T L r) (ht : IntervalModel 0 1 uniform T)
    {f : Lp ℂ 2 uniform} (hl : Live ht.preserves f)
    (he : p.mark L) (hw : L.w p.lose ≤ L.w p.win) : p.valid L := by
  refine ⟨he,hw.lt_of_ne ?_⟩
  have hh := h.realized.narrow h.pos hl
  unfold mark at he
  by_cases hx : p.above = true
  · simp only [hx,ite_true] at he
    exact Ne.symm (h.no_tie (h.two hl) hh he.1 he.2)
  simp only [ite_eq_right hx] at he
  exact h.no_tie (h.two hl) hh he.1 he.2

end Op
end
end IET.Chart

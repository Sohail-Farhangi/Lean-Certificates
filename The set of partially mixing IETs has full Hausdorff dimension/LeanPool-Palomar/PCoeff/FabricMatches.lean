module

public import PCoeff.FabricTimed
public import PCoeff.EdgeSeparate

/-! # An aligned point determines the common horizontal translation -/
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


open PMix.Fixed.Clock Edge
open scoped Matrix

theorem same_move {p q : B.Points} {s : ℝ}
    (hl : B.label q = B.label p) (hh : B.ht q = B.ht p)
    (he : B.absc q = B.absc p+s) :
    B.H.move s p = q := by
  change q.val.1.val.1 = p.val.1.val.1 at hl
  change q.val.2 = p.val.2 at hh
  change B.L q.val.1.val.1 + q.val.1.val.2 =
    B.L p.val.1.val.1 + p.val.1.val.2 + s at he
  rw [hl,add_assoc] at he
  have e := add_left_cancel he
  have hq := q.val.1.property
  change q.val.1.val.2 ∈ Ico 0 (B.w q.val.1.val.1) at hq
  rw [hl,e] at hq
  have hy : p.val.2 ∈ Ico 0 (B.r p.val.1.val.1) := p.property
  have h := B.along (i:=p.val.1.val.1) (x:=p.val.1.val.2) p.val.1.property hq hy
  have hr := B.put_inside q
  rw [B.top_eq,hl,e,hh] at hr
  rw [← B.put_inside p]
  exact h.trans hr

theorem match_move (hs : Separated B.row (height B.row B.z)) (ht : 0 ≤ t) :
    ∃ s, B.aligned t ⊆ (Defect.miss B.axes s t)ᶜ := by
  rcases (B.aligned t).eq_empty_or_nonempty with h|⟨q,hq⟩
  · exact ⟨0,by rw [h]; exact empty_subset _⟩
  obtain ⟨w,_,hw⟩ := B.timed ht hq
  refine ⟨B.row.jump B.w ⬝ᵥ vector w,?_⟩
  intro p hp
  obtain ⟨v,hv,hv'⟩ := B.timed ht hp
  have he := endpoint B.valid B.pos hv
  rw [jump_eq B.valid (hs v w (hv'.trans hw.symm)) B.w] at he
  exact fun hn ↦ hn (B.same_move hp.1 hp.2 he)

end Sheet

end Fabric

end PMix.Fixed

module

public import PMix.TraceCriterion
public import PMix.TracePlayback

/-! # Finite strips and continuous observables along the suspension -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Trace PMix.RoofMap
variable {ι α : Type*} [Nonempty α]

theorem fits_vertical (tag : Strip B.w → ι) (G : ι → ℝ → α) {f : C.Points → α}
    (hf : ∀ p, f p = G (tag p.val.1) p.val.2) (p : C.Points) :
    Fits (showTape (K := K) G) (fun u t ↦ f (C.V.move t u)) (fun u ↦ (C.read u).2) p := by
  intro a b
  obtain ⟨E,hE⟩ := C.upMap.playback (K := K) (fun x ↦ B.kr x.val.1) tag G p.val.1 a b
  refine ⟨E,fun t ht ↦ ?_⟩
  have he : C.V.move (t - (C.read p).2) p = C.upMap.project (p.val.1,t) := by
    rw [V,realize_time]
    change C.upMap.project (p.val.1,p.val.2 + (t-p.val.2)) = _
    rw [add_sub_cancel]
  change f (C.V.move (t - (C.read p).2) p) = _
  rw [he,hf]
  exact hE t ht

end PMix.Sectors.Board.Rows

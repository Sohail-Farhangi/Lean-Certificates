module

public import PMix.AccessHits

/-! # Window disagreement is ordinary displacement along one orbit -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

theorem misfit_eq (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) :
    C.misfit E i L u v = C.segmentHits (C.leftMark i u) (C.fault E (v-u)) L := by
  ext t
  simp only [misfit,ink,segmentHits,fault,mem_ofPred_eq,leftMark,C.up,
    show u+t+(v-u) = v+t by ring]

theorem misfit_swap (E : Set C.Points) (i : Fin (n+1)) (L u v : ℝ) :
    C.misfit E i L u v = C.misfit E i L v u := by
  ext t
  simp only [misfit,mem_ofPred_eq]
  tauto

theorem displacement {E : Set C.Points} {L a k b : ℝ}
    (h : ∀ t, b < t → t < 4*a → ∀ p, 2*k ≤ volume.real (C.segmentHits p (C.fault E t) L)) :
    C.Displaced E L a k b := by
  intro i u v _ _ _ _ hl hu
  rcases le_total v u with hv|hv
  · rw [abs_of_nonneg (sub_nonneg.mpr hv)] at hl hu
    rw [C.misfit_swap,C.misfit_eq]
    exact h _ hl hu _
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hv)] at hl hu
  rw [C.misfit_eq]
  exact h _ hl hu _

theorem hits_mono (p : C.Points) (E : Set C.Points) {s t : ℝ} (hst : s ≤ t) :
    volume.real (C.segmentHits p E s) ≤ volume.real (C.segmentHits p E t) :=
  measureReal_mono (fun _ h ↦ ⟨⟨h.1.1,h.1.2.trans_le hst⟩,h.2⟩) (C.hits_finite _ _ _)

end PMix.Sectors.Board.Rows

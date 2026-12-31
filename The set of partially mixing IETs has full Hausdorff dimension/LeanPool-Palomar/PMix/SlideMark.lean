module

public import PMix.SlideSync
public import PMix.ZipBorel

/-! # Collapsing each horizontal layer to its left endpoint -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

def mark (p : C.Points) := C.leftMark (C.label p) (C.ht p)

theorem mark_equal (p : C.Points) :
    C.label (C.mark p) = C.label p ∧ C.ht (C.mark p) = C.ht p :=
  C.leftMark_at (C.ht_in p)

theorem mark_meas : Measurable C.mark := by
  rw [show C.mark = (fun z : ℝ × ℝ ↦ C.put z.1 z.2) ∘
    (fun p ↦ (B.L (C.label p),C.ht p)) from rfl]
  exact (Zip.Return.mput C).comp (((measurable_of_countable B.L).comp C.mlabel).prodMk C.mht)

theorem mark_layer (s : Set C.Points) : C.Layer (C.mark ⁻¹' s) := by
  intro p q hl ht
  simp only [mem_preimage,mark,hl,ht]

end PMix.Sectors.Board.Rows

namespace PMix.Zip
open PMix.Rauzy PMix.Sectors PMix.Reversal Set
open scoped Matrix

variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}


variable {J : Subfield ℝ} {f : J} {T : Board f n} {c : ℝ}

open MeasureTheory
namespace Return
variable (C : B.Rows) (D : T.Rows)


variable {l : List (Arrow (Fin (n+1)))}
    {i : Fin (n+1)} {k : ℕ}

variable (F : Return B T c)
include F

theorem mark_dist {b : ℝ} (hw : ∀ i, T.w i ≤ b) (p : D.Points) :
    dist (C.read (unwrap C D c (D.mark p))) (C.read (unwrap C D c p)) ≤ c * b := by
  obtain ⟨hl,ht⟩ := D.mark_equal p
  obtain ⟨-,he,hx⟩ := F.synchronized C D hl ht
  change (C.read _).2 = (C.read _).2 at he
  have hu : (D.read (D.mark p)).1 ∈ piece (reversal n).top T.w (D.label p) := by
    rw [← hl]
    exact in_piece D _
  have hv : (D.read p).1 ∈ piece (reversal n).top T.w (D.label p) := in_piece D _
  rw [Prod.dist_eq,he,dist_self,Real.dist_eq,hx,abs_mul,abs_of_pos F.pos]
  refine max_le (mul_le_mul_of_nonneg_left ?_ F.pos.le)
    (mul_nonneg F.pos.le ((T.pos (D.label p)).le.trans (hw _)))
  apply le_trans _ (hw (D.label p))
  rw [abs_le]
  rw [piece,mem_Ico] at hu hv
  constructor <;> linarith

end Return
end PMix.Zip

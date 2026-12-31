module

public import PMix.CollisionSafe

/-! # The mark on a fixed level reads every point before the next roof -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

variable {E : Set C.Points} {L k : ℝ}

def ink (E : Set C.Points) (i : Fin (n+1)) (y : ℝ) : Prop := C.leftMark i y ∈ E

theorem ink_at (he : C.Layer E) {p : C.Points} (hp : p ∉ C.collar L)
    {s : ℝ} (hs : s ∈ Ico 0 (2*L)) :
    (C.V.move s p ∈ E ↔ C.ink E (C.label p) (C.ht p+s)) := by
  have hu : C.ht p + 2*L ≤ B.r (C.label p) := le_of_not_gt hp
  have hy : C.ht p+s ∈ Ico 0 (B.r (C.label p)) :=
    ⟨add_nonneg (C.ht_in p).1 hs.1,(add_lt_add_right hs.2 _).trans_le hu⟩
  have hm := C.leftMark_at hy
  have hv := C.rise p s hy
  exact he _ _ (hv.1.trans hm.1.symm) (hv.2.trans hm.2.symm)

def errors (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :=
  (fun t ↦ d+t) ⁻¹' (Prod.mk p ⁻¹' tube (fun t ↦ ⇑(C.V.together.move t)) (C.clash E) (2*L))

theorem errors_finite (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :
    volume (C.errors E L p d) ≠ ⊤ := by
  rw [errors,measure_preimage_add]
  apply ne_top_of_le_ne_top (show volume (Ico (0:ℝ) (2*L)) ≠ ⊤ by
    rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  exact measure_mono fun _ h ↦ h.1

theorem errors_mass (E : Set C.Points) (L : ℝ) (p : C.Pair) (d : ℝ) :
    volume.real (C.errors E L p d) = C.cost E L p := by
  rw [measureReal_def,errors,measure_preimage_add]
  rfl

end PMix.Sectors.Board.Rows

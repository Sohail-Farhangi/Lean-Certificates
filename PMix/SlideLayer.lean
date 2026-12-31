module

public import PMix.SlideUniform
public import PMix.ZipBorel

/-! # Read a horizontal layer at its left endpoint -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

def Layer (E : Set C.Points) : Prop :=
  ∀ p q, C.label p = C.label q → C.ht p = C.ht q → (p ∈ E ↔ q ∈ E)

def leftMark (i : Fin (n+1)) (y : ℝ) := C.put (B.L i) y

theorem leftMark_meas (i : Fin (n+1)) : Measurable (C.leftMark i) :=
  by
    rw [show C.leftMark i = (fun z : ℝ × ℝ ↦ C.put z.1 z.2) ∘
      (fun t : ℝ ↦ (B.L i,t)) from rfl]
    exact (Zip.Return.mput C).comp (measurable_const.prodMk measurable_id)

theorem leftMark_at {i : Fin (n+1)} {y : ℝ} (hy : y ∈ Ico 0 (B.r i)) :
    C.label (C.leftMark i y) = i ∧ C.ht (C.leftMark i y) = y := by
  have he := C.coords (i := i) (x := 0) ⟨le_rfl,B.pos i⟩ hy
  rw [add_zero] at he
  rw [leftMark,he]
  exact ⟨rfl,rfl⟩

def band (E : Set C.Points) (i : Fin (n+1)) :=
  Ico 0 (B.r i) ∩ C.leftMark i ⁻¹' E

theorem band_meas {E : Set C.Points} (h : MeasurableSet E) (i : Fin (n+1)) :
    MeasurableSet (C.band E i) :=
  measurableSet_Ico.inter (h.preimage (C.leftMark_meas _))

theorem band_eq {E : Set C.Points} (h : C.Layer E) (i : Fin (n+1)) :
    C.tile i ∩ C.ht ⁻¹' C.band E i = C.tile i ∩ E := by
  ext p
  by_cases hi : p ∈ C.tile i
  · have he : C.label p = i := hi
    have hy := C.ht_in p
    rw [he] at hy
    obtain ⟨hl,ht⟩ := C.leftMark_at hy
    have hm := h (C.leftMark i (C.ht p)) p (hl.trans he.symm) ht
    simp only [band,mem_inter_iff,mem_preimage,hi,hy,hm,true_and]
  simp only [mem_inter_iff,hi,false_and]

end PMix.Sectors.Board.Rows

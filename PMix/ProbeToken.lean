module

public import PMix.ProbeOpen
public import PMix.AccessFault

/-! # Layer events as pullbacks from a fixed label-height space -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Variation PMix.Zip PMix.Isolation
variable {S : Set (Fin (n+1) × ℝ)} {E : Set C.Points}


def token (a : C.Points) := (C.label a,C.ht a)

theorem mtoken : Measurable C.token := C.mlabel.prodMk C.mht

def tokenP (p : Plane) := C.token (C.put p.1 p.2)

theorem mtokenP : Measurable C.tokenP := C.mtoken.comp (Return.mput C)

theorem token_read (a : C.Points) : C.tokenP (C.read a) = C.token a := by
  have h : C.put (C.read a).1 (C.read a).2 = a := C.put_inside a
  rw [tokenP,h]

theorem token_layer (S : Set (Fin (n+1) × ℝ)) : C.Layer (C.token ⁻¹' S) := by
  intro p q hi hy
  simp only [mem_preimage,token,hi,hy]

theorem express_token (h : C.Layer E) (hm : MeasurableSet E) :
    ∃ S : Set (Fin (n+1) × ℝ), MeasurableSet S ∧ E = C.token ⁻¹' S := by
  refine ⟨(fun z : Fin (n+1) × ℝ ↦ C.leftMark z.1 z.2) ⁻¹' E,
    hm.preimage (measurable_from_prod_countable_right (C.leftMark_meas)),?_⟩
  ext a
  obtain ⟨hi,hy⟩ := C.leftMark_at (C.ht_in a)
  exact (h _ a hi hy).symm

end PMix.Sectors.Board.Rows

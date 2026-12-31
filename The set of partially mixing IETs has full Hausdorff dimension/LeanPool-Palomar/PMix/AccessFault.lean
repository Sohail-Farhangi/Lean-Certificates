module

public import PMix.CollisionSafe

/-! # Shifts inside the same rectangle preserve horizontal dependence -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}


open PMix.Variation PMix.Isolation

def fault (E : Set C.Points) (t : ℝ) := {p | ¬ (p ∈ E ↔ C.V.move t p ∈ E)}
def core (E : Set C.Points) (t : ℝ) :=
  C.fault E t ∩ {p | C.ht p+t < B.r (C.label p)}
def loss (t : ℝ) := {p | B.r (C.label p) ≤ C.ht p+t}

theorem mfault {E : Set C.Points} (he : MeasurableSet E) (t : ℝ) :
    MeasurableSet (C.fault E t) :=
  (C.clash_meas he).preimage (measurable_id.prodMk (C.vertical_meas t))

theorem mcore {E : Set C.Points} (he : MeasurableSet E) (t : ℝ) :
    MeasurableSet (C.core E t) :=
  (C.mfault he t).inter (measurableSet_lt (C.mht.add measurable_const)
    ((measurable_of_countable B.r).comp C.mlabel))

theorem mloss (t : ℝ) : MeasurableSet (C.loss t) :=
  measurableSet_le ((measurable_of_countable B.r).comp C.mlabel) (C.mht.add measurable_const)

theorem loss_layer (t : ℝ) : C.Layer (C.loss t) := by
  intro p q hl hy
  simp only [loss,mem_ofPred_eq,hl,hy]

theorem core_layer {E : Set C.Points} (he : C.Layer E) {t : ℝ} (ht : 0 ≤ t) :
    C.Layer (C.core E t) := by
  intro p q hl hy
  have hs := he p q hl hy
  have ha : C.ht p + t < B.r (C.label p) ↔ C.ht q + t < B.r (C.label q) := by rw [hl,hy]
  change (p ∈ C.fault E t ∧ C.ht p + t < B.r (C.label p)) ↔
    (q ∈ C.fault E t ∧ C.ht q + t < B.r (C.label q))
  rw [ha]
  apply and_congr_left
  intro h
  have hp := C.rise p t ⟨add_nonneg (C.ht_in p).1 ht,ha.mpr h⟩
  have hq := C.rise q t ⟨add_nonneg (C.ht_in q).1 ht,h⟩
  have hv := he _ _ (hp.1.trans (hl.trans hq.1.symm))
    (hp.2.trans ((congrArg (· + t) hy).trans hq.2.symm))
  simp only [fault,mem_ofPred_eq,hs,hv]

end PMix.Sectors.Board.Rows

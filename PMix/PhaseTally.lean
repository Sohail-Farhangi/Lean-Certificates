module

public import PMix.PhaseNumber
public import PMix.AccessFault

/-! # The signed count cocycle on the whole surface -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}


def tallyAt (t : ℝ) (p : C.Points) := number B.r (C.ht p + t - C.ht (C.V.move t p))

theorem tally_spec (t : ℝ) (p : C.Points) :
    coord B.r (C.tallyAt t p) = C.ht p + t - C.ht (C.V.move t p) := by
  obtain ⟨v,hv,_⟩ := C.period p t
  exact number_spec ⟨-v,by rw [map_neg,← hv,neg_sub]; rfl⟩

theorem tally_zero (p : C.Points) : C.tallyAt 0 p = 0 := by
  apply B.indep
  change coord B.r (C.tallyAt 0 p) = coord B.r 0
  rw [C.tally_spec,C.V.zero,add_zero,sub_self,map_zero]

theorem tally_add (s t : ℝ) (p : C.Points) :
    C.tallyAt (s+t) p = C.tallyAt s p + C.tallyAt t (C.V.move s p) := by
  have hi : Function.Injective (coord B.r) := B.indep
  apply hi
  rw [map_add,C.tally_spec,C.tally_spec,C.tally_spec,C.V.add]
  ring

theorem mtally (t : ℝ) : Measurable (C.tallyAt t) :=
  mnumber (r:=fun _ ↦ B.r) measurable_const
    ((C.mht.add measurable_const).sub (C.mht.comp (C.vertical_meas t)))
    (fun _ ↦ B.indep) (fun p ↦ ⟨_,C.tally_spec t p⟩)

theorem tally_flat (p : C.Points) (h : C.ht p+t ∈ Ico 0 (B.r (C.label p))) :
    C.tallyAt t p = 0 := by
  rw [tallyAt,(C.rise p t h).2,sub_self]
  exact number_zero B.indep

end PMix.Sectors.Board.Rows

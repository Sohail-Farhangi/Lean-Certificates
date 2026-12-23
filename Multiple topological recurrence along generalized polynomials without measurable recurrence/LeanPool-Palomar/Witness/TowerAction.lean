module
public import Witness.Full
/-! The rank-one base action. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C)

theorem link_meas (n g : ZZ) (j : ℕ) : MeasurableSet {x | B.Link j n x g} := by
  let D : Set (ℕ × ℕ) := {p |
    (B.A j).read p.1 + 1 < C.P j ∧
    (B.A j).read p.2 + 1 < C.P j ∧
    ((B.A j).read p.2 : ℤ) = (B.A j).read p.1 + n.toAdd ∧
    atTime p.2 * (atTime p.1)⁻¹ = g}
  have hm := (C.measurable j).prodMk ((C.measurable j).comp (C.R.preserves g).measurable)
  apply (hm (Set.to_countable D).measurableSet).congr
  ext x
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h => ⟨h.source,h.target,h.offset,h.exact_move⟩⟩

theorem shift_meas (n g : ZZ) : MeasurableSet {x | B.shiftBy n x = g} := by
  have eq : {x | B.shiftBy n x = g} =
      ({x | B.regular x} ∩ ⋃ j, {x | B.Link j n x g}) ∪
      ({x | B.regular x}ᶜ ∩ { _x : X | g = 1}) := by
    ext x
    simp only [mem_ofPred_eq,mem_union,mem_inter_iff,mem_iUnion,mem_compl_iff]
    constructor
    · intro h
      have h' := B.realizes n x
      rw [h,Motion] at h'
      by_cases hx : B.regular x
      · rw [ite_eq_left hx] at h'
        exact Or.inl ⟨hx,h'.exists⟩
      · rw [ite_eq_right hx] at h'
        exact Or.inr ⟨hx,h'⟩
    · rintro (⟨hx,j,hj⟩|⟨hx,rfl⟩)
      · exact hj.realizes hx
      · exact (B.realizes n x).unique (by simp [Motion,hx])
  rw [eq]
  refine (B.regular_meas.inter (MeasurableSet.iUnion (B.link_meas n g))).union
    (B.regular_meas.compl.inter ?_)
  by_cases hg : g = 1 <;> simp [hg]

theorem inverse (n : ZZ) : Function.LeftInverse (B.move n⁻¹) (B.move n) := by
  intro x
  change (B.move n⁻¹ ∘ B.move n) x = _
  rw [← B.move_mul,inv_mul_cancel,B.move_one]; rfl

def base : Dyn X where
  measure := C.R.measure
  probability := inferInstance
  act := B.move
  act_one := B.move_one
  act_mul := B.move_mul
  preserves n := by
    have hr : Function.RightInverse (B.move n⁻¹) (B.move n) := by
      simpa [Function.RightInverse] using B.inverse n⁻¹
    exact full_group C.R (B.shiftBy n) (B.shift_meas n)
      ⟨(B.inverse n).injective,hr.surjective⟩

variable {B} {x : X} {n : ZZ} {j : ℕ}
theorem live (hx : B.regular x) (n : ZZ) : B.regular (B.base.act n x) :=
  (B.realizes n x).regular hx

theorem local_motion (hx : B.regular x) (hs : B.level j x + 1 < C.P j)
    (lo : 0 ≤ (B.level j x : ℤ) + n.toAdd)
    (hi : (B.level j x : ℤ) + n.toAdd + 1 < C.P j) :
    (B.level j (B.base.act n x) : ℤ) = B.level j x + n.toAdd ∧
    ∀ k ≥ j, C.digit k (B.base.act n x) = C.digit k x := by
  obtain ⟨g,hg⟩ := B.link_exists hs lo hi
  have he : B.base.act n x = C.R.act g x := by
    change C.R.act (B.shiftBy n x) x = _
    rw [hg.realizes hx]
  rw [he]
  exact ⟨hg.offset,fun _ hk => hg.digit hk⟩
end Witness.Tower.Plan

module

public import PMix.SuspensionProduct

/-! # Area on a strip and the disjoint return pieces -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set MeasureTheory
variable {A : Type*} [MeasurableSpace A] {R : RoofMap A}
  {μ : Measure A} [SFinite μ]


def area (R : RoofMap A) (μ : Measure A) : Measure R.Phase :=
  ((μ.prod volume).restrict R.strip).map R.project

def patch (R : RoofMap A) (t : ℝ) (E : Set R.Phase) (i : ℤ) :=
  (R.project ⁻¹' E ∩ R.strip) ∩ (R.exponent ∘ translate (-t)) ⁻¹' {-i}

omit [MeasurableSpace A] in
theorem apart (R : RoofMap A) (t : ℝ) (E : Set R.Phase) :
    Pairwise (fun i j ↦ Disjoint (R.patch t E i) (R.patch t E j)) := by
  exact fun _ _ h ↦ disjoint_left.mpr fun _ ha hb ↦ h (neg_injective
    ((mem_singleton_iff.mp ha.2).symm.trans (mem_singleton_iff.mp hb.2)))

omit [MeasurableSpace A] in
theorem pieces (R : RoofMap A) (t : ℝ) (E : Set R.Phase) :
    R.project ⁻¹' ((R.move t) ⁻¹' E) ∩ R.strip ⊆
      ⋃ i : ℤ, (⇑(R.deck ^ i) ∘ translate t) ⁻¹' R.patch t E i := by
  rintro p ⟨ha,hp⟩
  let i := R.exponent (translate t p)
  refine mem_iUnion.mpr ⟨i,⟨?_,R.exp_spec _⟩,?_⟩
  · change R.project ((R.deck ^ i) (translate t p)) ∈ E
    rw [R.project_shift,← R.advance_project]
    exact ha
  change R.exponent (translate (-t) ((R.deck ^ i) (translate t p))) = -i
  have he : translate (-t) (translate t p) = p := by simp [translate]
  rw [R.shift_commute,he,R.exp_shift,R.exp_zero hp,zero_sub]

namespace Regular
variable (h : R.Regular)
include h

theorem piece_meas {E : Set R.Phase} (he : MeasurableSet E) (t : ℝ) (i : ℤ) :
    MeasurableSet (R.patch t E i) :=
  ((he.preimage h.project).inter h.strip).inter
    ((measurableSet_singleton (-i)).preimage
      (h.exponent.comp (measurable_fst.prodMk (measurable_snd.add measurable_const))))

end Regular
end PMix.RoofMap

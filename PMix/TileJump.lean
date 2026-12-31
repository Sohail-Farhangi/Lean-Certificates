module

public import PMix.SeamBorel

/-! # Measurable equidecompositions by a countable family of translations -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {u : X → ℝ × ℝ} {v : Y → ℝ × ℝ}

def jumpSet (u : X → ℝ × ℝ) (v : Y → ℝ × ℝ) (f : X → Y)
    (s : Set X) (d : ℝ × ℝ) := s ∩ {p | v (f p) - u p = d}

theorem jump_meas (hu : Measurable u) (hv : Measurable v) {f : X → Y} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) (d : ℝ × ℝ) :
    MeasurableSet (jumpSet u v f s d) :=
  hs.inter (measurableSet_eq_fun ((hv.comp hf).sub hu) measurable_const)

omit [MeasurableSpace X] [MeasurableSpace Y] in
theorem jump_volume (f : X → Y) (s : Set X) (d : ℝ × ℝ) :
    volume ((v ∘ f) '' jumpSet u v f s d) = volume (u '' jumpSet u v f s d) := by
  have : (volume : Measure (ℝ × ℝ)).IsAddRightInvariant :=
    inferInstanceAs (Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)).IsAddRightInvariant
  rw [← measure_preimage_add_right volume d ((v ∘ f) '' jumpSet u v f s d)]
  apply congrArg
  ext z
  constructor
  · rintro ⟨p,hp,he⟩
    have hx : v (f p) = u p + d := (sub_eq_iff_eq_add'.mp hp.2)
    exact ⟨p,hp,add_right_cancel (hx.symm.trans he)⟩
  rintro ⟨p,hp,rfl⟩
  exact ⟨p,hp,sub_eq_iff_eq_add'.mp hp.2⟩

end PMix.Sectors

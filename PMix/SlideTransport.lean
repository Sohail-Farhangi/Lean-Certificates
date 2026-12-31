module

public import PMix.SlideFloor
public import PMix.SlideUniform
public import PMix.ZipPairs

/-! # Vertical invariant laws transport across every rescaled return -/
@[expose] public section
noncomputable section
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

variable {m : Measure C.Points}

theorem transport_back (m : Measure C.Points) : MeasurePreserving (unwrap C D c)
    (m.map (F.invert C D).symm) m := by
  refine ⟨borel C D c,?_⟩
  rw [Measure.map_map (borel C D c) (F.invert C D).symm.measurable]
  have he : unwrap C D c ∘ (F.invert C D).symm = id :=
    funext fun x ↦ (F.invert C D).apply_symm_apply x
  rw [he,Measure.map_id]

theorem transport (h : C.Invariant m) : D.Invariant (m.map (F.invert C D).symm) := by
  intro t
  let E := F.invert C D
  have he : D.V.move t ∘ E.symm = E.symm ∘ C.V.move (c⁻¹ * t) := by
    funext x
    apply E.injective
    rw [Function.comp_apply,Function.comp_apply,E.apply_symm_apply]
    exact (F.vertical C D t (E.symm x)).trans
      (congrArg (C.V.move (c⁻¹*t)) (E.apply_symm_apply x))
  refine ⟨D.vertical_meas t,?_⟩
  rw [Measure.map_map (D.vertical_meas t) E.symm.measurable,he,
    ← Measure.map_map E.symm.measurable (C.vertical_meas _),(h _).map_eq]

end Return
end PMix.Zip

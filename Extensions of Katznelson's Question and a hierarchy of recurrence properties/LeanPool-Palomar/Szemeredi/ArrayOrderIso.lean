module
public import Szemeredi.ArrayLift
public import Szemeredi.ArrayLocality
public import Mathlib.Order.Extension.Linear
public import Mathlib.Data.Finset.Sort

/-! # Ordering a partially ordered family of joint and exposed variables -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace

namespace Szemeredi.Graph.Lift

open Seeds

variable {J X Y Ω : Type} [PartialOrder J] [MeasurableSpace X] [MeasurableSpace Y]

theorem ordered_index (J : Type) [PartialOrder J] [Fintype J] :
    ∃ e : Fin (Fintype.card J) ≃ J, Monotone e.symm := by
  let c : J ≃ LinearExtension J := Equiv.refl J
  let _ : Fintype (LinearExtension J) := Fintype.ofEquiv J c
  let f := Fintype.orderIsoFinOfCardEq (LinearExtension J) (Fintype.card_congr c.symm)
  refine ⟨f.toEquiv.trans c.symm,fun _ _ h => ?_⟩
  exact f.symm.monotone ((toLinearExtension (α := J)).monotone h)

abbrev obs (a : Ω → Cell J X) (j : J) := observed (fun w => a w j)

abbrev lower (a : Ω → Cell J X) (j : J) := localField (obs a) (Iio j)

variable [m₀ : MeasurableSpace Ω] {μ : Measure Ω}
  {a : Ω → Cell J X} {b : Ω → Cell J Y}

/-- Full observation b and exposed observation a at every support. -/
structure Conditional (μ : Measure Ω) (a : Ω → Cell J X) (b : Ω → Cell J Y) : Prop where
  ma : Measurable a
  mb : Measurable b
  exposed : ∀ j, obs a j ≤ obs b j
  nested : ∀ j, lower b j ≤ obs b j
  hierarchy : ∀ j, RelativeTo μ (obs b j) (localField (obs b) {i | ¬ j ≤ i}) (lower b j)
  project : ∀ j, RelativeTo μ (obs a j) (lower b j) (lower a j)

variable {n : ℕ} (e : Fin n ≃ J)

def reorder (z : Cell J X) : Fin n → X := z ∘ e

omit [PartialOrder J] in
theorem measurable_reorder : Measurable (reorder (X := X) e) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

def earlier (i : Fin n) : Set (Fin n) := {r | e r < e i}

theorem earlier_order (he : Monotone e.symm) :
    ∀ i, ∀ r ∈ earlier e i, r.val < i.val := by
  intro i r hr
  have h : e r < e i := hr
  have ht : e.symm (e r) < e.symm (e i) :=
    (he h.le).lt_of_ne (e.symm.injective.ne h.ne)
  exact (show r < i by simpa using ht)

omit m₀ in
theorem ordered_lower (a : Ω → Cell J X) (i : Fin n) :
    Seeds.Diagram.lower (earlier e) (reorder e ∘ a) i = lower a (e i) := by
  apply le_antisymm
  · exact iSup_le fun r => le_localField (obs a) (show e r.val ∈ Iio (e i) from r.prop)
  · refine iSup_le fun j => iSup_le fun hj => ?_
    have ht : e.symm j ∈ earlier e i := by simp [earlier,show j < e i from hj]
    refine le_iSup_of_le (⟨e.symm j,ht⟩ : earlier e i) ?_
    change obs a j ≤ obs a (e (e.symm j))
    rw [e.apply_symm_apply]

theorem Conditional.ordered [IsProbabilityMeasure μ] (h : Conditional μ a b)
    (he : Monotone e.symm) :
    Seeds.Diagram.Ordered μ (earlier e) (reorder e ∘ a) (reorder e ∘ b) := by
  refine ⟨(measurable_reorder e).comp h.ma,(measurable_reorder e).comp h.mb,
    earlier_order e he,fun i => h.exposed (e i),?_,?_,?_⟩
  · intro i
    rw [ordered_lower]
    exact h.nested _
  · intro i
    rw [ordered_lower]
    apply (h.hierarchy (e i)).shrink h.mb.eval.comap_le
      (localField_le _ (fun _ => h.mb.eval.comap_le) _)
    · refine iSup_le fun r => iSup_le fun hr => le_localField (obs b)
        (show e r ∈ {j | ¬ e i ≤ j} from fun hle => ?_)
      have ht := he hle
      rw [e.symm_apply_apply,e.symm_apply_apply] at ht
      exact (not_le_of_gt hr) ht
    rw [← ordered_lower e b i]
    exact Seeds.Diagram.lower_prior _ _ (earlier_order e he) _
  · intro i
    rw [ordered_lower,ordered_lower]
    exact h.project _

end Szemeredi.Graph.Lift

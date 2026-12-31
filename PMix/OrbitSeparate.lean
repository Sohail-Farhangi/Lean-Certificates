module

public import PMix.OrbitDrift

/-! # From set separation to comparison with the independent coupling -/
@[expose] public section
noncomputable section
namespace PMix.Twist
open MeasureTheory Filter Set PMix.Components PMix.Sectors
open scoped Topology
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {m : Measure X} {ν : Measure (X × X)} {T : Motion X}


def Separated (m : Measure X) (ν : Measure (X × X)) :=
  ∀ ε : ℝ, 0 < ε → ∃ K > 0, ∀ E : Set X, MeasurableSet E →
    (m.prod m).real (boundary E) ≤ ε + K*ν.real (boundary E)

theorem prod_boundary [IsProbabilityMeasure m] (E : Set X) :
    (m.prod m).real (boundary E) ≤ 2*(m.real E * m.real Eᶜ) := by
  have hh : boundary E ⊆ E ×ˢ Eᶜ ∪ Eᶜ ×ˢ E := by
    intro x
    simp only [boundary,mem_ofPred_eq,mem_union,mem_prod,mem_compl_iff]
    tauto
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans_eq ?_)
  simp only [measureReal_def,Measure.prod_prod,ENNReal.toReal_mul]
  ring

theorem separate [IsProbabilityMeasure m]
    (hm : ∀ t, MeasurePreserving (T.move t) m m)
    (he : ErgodicLaw (fun t ↦ ⇑(T.move t)) m)
    (h : ∀ e : ℝ, 0 < e → ∃ b > 0, ∀ E : Set X, MeasurableSet E → ∀ t : ℝ,
      0 ≤ t → e < m.real (drift T t E) → b < ν.real (boundary E)) :
    Separated m ν := by
  intro ε hε
  obtain ⟨b,hb,hg⟩ := h _ (half_pos hε)
  refine ⟨b⁻¹,inv_pos.mpr hb,?_⟩
  intro E hE
  rcases le_total (ν.real (boundary E)) b with hu|hu
  · have he' := drift_hit hm he hE (b:=ε/2) fun t ht ↦
      le_of_not_gt (fun hw ↦ hu.not_gt (hg E hE t ht hw))
    refine (prod_boundary E).trans (le_add_of_le_of_nonneg ?_
      (mul_nonneg (inv_pos.mpr hb).le measureReal_nonneg))
    linarith only [he']
  have hk : 1 ≤ b⁻¹ * ν.real (boundary E) := (le_inv_mul_iff₀ hb).mpr (by simpa using hu)
  have hz : (m.prod m).real (boundary E) ≤ 1 :=
    (measureReal_mono (subset_univ _)).trans_eq probReal_univ
  exact hz.trans (le_add_of_nonneg_of_le hε.le hk)

end PMix.Twist

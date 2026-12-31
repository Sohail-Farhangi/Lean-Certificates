module

public import PCoeff.Partition
public import PMix.RauzyIntervals

/-! # A nontrivial invariant initial interval prevents partial mixing -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy Finset
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}


theorem no_split {T : ℝ → ℝ} (h : hasPM T) (h₀ : 0 < u) (h₁ : u < 1)
    (ht : MapsTo T (Ico 0 u) (Ico 0 u)) : False := by
  obtain ⟨a,ha,_,hm⟩ := h
  have hh := hm (Ico 0 u) (Ico u 1) measurableSet_Ico measurableSet_Ico
  have he : corr T (Ico 0 u) (Ico u 1) = fun _ ↦ 0 := by
    funext n
    have hs : Ico 0 u ∩ (T^[n]) ⁻¹' Ico u 1 = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hx ↦
        ((ht.iterate n hx.1).2.not_ge hx.2.1)
    simp [corr,hs]
  rw [he,liminf_const] at hh
  have hv₁ : μ.real (Ico 0 u) = u := by
    rw [μ,measureReal_def,Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico le_rfl h₁.le),Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h₀.le),sub_zero]
  have hv₂ : μ.real (Ico u 1) = 1-u := by
    rw [μ,measureReal_def,Measure.restrict_apply measurableSet_Ico,
      inter_eq_left.mpr (Ico_subset_Ico h₀.le le_rfl),Real.volume_Ico,
      ENNReal.toReal_ofReal (sub_nonneg.mpr h₁.le)]
  rw [hv₁,hv₂] at hh
  exact (mul_pos (mul_pos ha h₀) (sub_pos.mpr h₁)).not_ge hh

end Order

end PMix.Fixed

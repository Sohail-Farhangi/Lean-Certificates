module
public import Revision.XWPoint

/-! Transfer a visit using a test function distinguishing the point from the closed complement. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

variable {Y : Type} [TopologicalSpace Y] [T4Space Y]

theorem back {x : X} (hx : x ∈ μ.support)
    (P Q : C(X,Y)) (h : ∀ g : C(Y,ℂ), (∫ y, g (P y) ∂μ) = ∫ y, g (Q y) ∂μ)
    {U : Set Y} (hu : IsOpen U) (h₀ : Q x ∈ U) : ∃ y, P y ∈ U := by
  obtain ⟨f,hf,hx',hne⟩ := exists_continuous_zero_one_of_isClosed hu.isClosed_compl
    (isClosed_singleton (x:=Q x)) (by simpa using h₀)
  have hh : 0 < ∫ y, f (Q y) ∂μ := positive_at hx (f.continuous.comp Q.continuous)
    (fun y => (hne _).1) (by rw [hx' (Set.mem_singleton _)]; exact one_ne_zero)

  by_contra! hn
  have hz : ∀ y, f (P y) = 0 := fun y => hf (hn y)
  have he := h ⟨fun y => (f y : ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  simp only [ContinuousMap.coe_mk,hz,Complex.ofReal_zero,integral_zero,integral_complex_ofReal] at he
  exact hh.ne (Complex.ofReal_injective (by rw [Complex.ofReal_zero]; exact he))


end Katznelson.Lifting.Averaging.Phase
end

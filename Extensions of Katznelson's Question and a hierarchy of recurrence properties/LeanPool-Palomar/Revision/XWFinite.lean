module
public import Revision.XWAlong
public import Revision.XWOrder
public import Revision.XWPure

/-! Closed laws for a finite list of polynomial characters by simultaneous arithmetic localization. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.Phase
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MeasureTheory
variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {T : System X} {r : ℤ}

variable [MetrizableSpace X] {I J : Type} [Fintype I]

theorem finite_law {p : I → Polynomial ℤ} (hp : Across (values p))
    {x : X} (hd : DenseRange (fun n => T n x))
    (F : J → C(X,UnitAddCircle)) (φ : J → (I → ℤ) →+ UnitAddCircle)
    (hF : ∀ j, read T x (F j) = φ j ∘ values p) (D : Finset J) :
    ∃ μ : ProbabilityMeasure X, ∀ j ∈ D, μ ∈ Pure (F j) := by
  obtain ⟨m,hm,hdv⟩ := common D.finite_toSet (fun j r =>
    Cycles (φ j ∘ values p) → ∀ n, (∀ i, (r:ℤ) ∣ values p n i) →
      φ j (values p n) = 0) (by
    intro j _
    by_cases h : Cycles (φ j ∘ values p)
    · obtain ⟨k,hk,hh⟩ := kills h
      refine ⟨k,hk,fun r hr _ n hn => hh n (fun i => dvd_trans ?_ (hn i))⟩
      exact_mod_cast hr
    exact ⟨1,one_pos,fun _ _ hv => (h hv).elim⟩)
  obtain ⟨b,hb⟩ := hp m hm
  obtain ⟨μ,hμ,hs⟩ := law T x b m
  refine ⟨μ,fun j hj => ?_⟩
  by_cases he : (∫ y, e (F j y) ∂(μ : Measure X)) = 0
  · exact Or.inl he
  have hc := periodic_of_mass hμ (by exact_mod_cast hm) hd (f:=F j)
    (d:=(order p (φ j)).choose) (by rw [hF]; exact (order p (φ j)).choose_spec) he
  rw [hF] at hc
  have hz : closure (Set.range (fun n : ℤ => T (b+n*m) x)) ⊆ {y | F j y = 0} := by
    apply closure_minimal _ (isClosed_eq (F j).continuous continuous_const)
    rintro _ ⟨n,rfl⟩
    exact (congrFun (hF j) _).trans (hdv j hj m dvd_rfl hc _ (hb n))
  right
  calc
    _ = ∫ _ : X, (0:ℝ) ∂(μ : Measure X) := by
      apply integral_congr_ae
      filter_upwards [hs] with y hy using norm_eq_zero.mpr (hz hy)
    _ = 0 := by simp


end Katznelson.Lifting.Averaging.Phase
end

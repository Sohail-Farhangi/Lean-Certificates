module
public import Witness.TestFlip
public import Mathlib.MeasureTheory.Function.ContinuousMapDense
/-! Almost everywhere convergence of the maps gives strong convergence
of the Koopman operators. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X]
  [BorelSpace X] {T : Dyn X} [T.measure.WeaklyRegular] {J : X → X} {S : Set ℕ}

theorem strong_of_ae (hm : MeasurePreserving J T.measure T.measure)
    (hi : Function.Involutive J)
    (h : ∀ᵐ x ∂T.measure, Tendsto (fun n => advance T n x) (via S) (𝓝 (J x))) :
    StrongFlip T.koopmanRep (pull hm hi) S := by
  intro f
  have hd := ContinuousMap.toLp_denseRange (α := X) (E := ℂ) (p := 2) (μ := T.measure)
    (𝕜 := ℂ) (by norm_num)
  refine closure_minimal ?_ (strong_closed _ _ _) (hd f)
  rintro _ ⟨g,rfl⟩
  let u := ContinuousMap.toLp 2 T.measure ℂ g
  have hg : ⇑u =ᵐ[T.measure] ⇑g := ContinuousMap.coeFn_toLp _ g
  have hu (n : ℕ) : ⇑(T.koopmanRep (atTime n) u) =ᵐ[T.measure]
      fun x => g (advance T n x) :=
    (koop_ae T (atTime n) u).trans ((T.preserves _).quasiMeasurePreserving.ae_eq_comp hg)
  have hv : ⇑(pull hm hi u) =ᵐ[T.measure] fun x => g (J x) :=
    (pull_ae hm hi u).trans (hm.quasiMeasurePreserving.ae_eq_comp hg)
  apply bounded_tendsto (‖g‖ + ‖g‖)
  · refine .of_forall fun n => ?_
    filter_upwards [hu n,hv] with x hx hy
    exact (norm_sub_le _ _).trans (add_le_add (hx ▸ g.norm_coe_le_norm _) (hy ▸ g.norm_coe_le_norm _))
  · filter_upwards [ae_all_iff.mpr hu,hv,h] with x hx hy hz
    rw [hy]
    exact ((g.continuous.tendsto _).comp hz).congr' (.of_forall fun n => (hx n).symm)
end Witness

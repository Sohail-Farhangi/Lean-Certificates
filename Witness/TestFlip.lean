module
public import Witness.Pull
/-! From a flip on a generating family of finite tests to a strong limit. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X D : Type*} [MeasurableSpace X]

theorem strong_closed {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (S : Set ℕ) (U : Rep H) (V : H ≃ₗᵢ[ℂ] H) :
    IsClosed {x | Tendsto (fun n => U (atTime n) x) (via S) (𝓝 (V x))} := by
  apply isClosed_of_closure_subset
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε / 3 := by positivity
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx _ hp
  filter_upwards [Metric.tendsto_nhds.mp hy _ hp] with n hn
  let u := U (atTime n)
  change dist (u y) (V y) < _ at hn
  change dist (u x) (V x) < ε
  have ha := dist_triangle (u x) (u y) (V x)
  have hb := dist_triangle (u y) (V y) (V x)
  rw [u.isometry.dist_eq] at ha
  rw [V.isometry.dist_eq,dist_comm y x] at hb
  linarith

theorem strong_of_tests {T : Dyn X} {q : ℕ → X → D} (hq : Exhausts q)
    {J : X → X} (hm : MeasurePreserving J T.measure T.measure) (hi : Function.Involutive J)
    {S : Set ℕ}
    (h : ∀ j, ∀ᵐ x ∂T.measure, ∀ᶠ n in via S, q j (advance T n x) = q j (J x)) :
    StrongFlip T.koopmanRep (pull hm hi) S := by
  intro f
  refine cylinder_induction hq (fun x => Tendsto (fun n => T.koopmanRep (atTime n) x)
    (via S) (𝓝 (pull hm hi x))) ?_ ?_ (strong_closed _ _ _) f

  · intro j B c
    let A := q j ⁻¹' B
    let g := indicatorConstLp 2 (hq.meas ⟨j,B,rfl⟩) (measure_ne_top T.measure A) c
    let b := B.indicator (fun _ => c)
    have hg : ⇑g =ᵐ[T.measure] b ∘ q j := indicatorConstLp_coeFn
    have hb : ∀ d, ‖b d‖ ≤ ‖c‖ := by
      intro d
      by_cases e : d ∈ B <;> simp [b,e]
    have hu (n : ℕ) : ⇑(T.koopmanRep (atTime n) g) =ᵐ[T.measure]
        fun x => b (q j (advance T n x)) :=
      (koop_ae T (atTime n) g).trans ((T.preserves _).quasiMeasurePreserving.ae_eq_comp hg)
    have hv : ⇑(pull hm hi g) =ᵐ[T.measure] fun x => b (q j (J x)) :=
      (pull_ae hm hi g).trans (hm.quasiMeasurePreserving.ae_eq_comp hg)
    apply bounded_tendsto (‖c‖ + ‖c‖)
    · refine .of_forall fun n => ?_
      filter_upwards [hu n,hv] with x hx hy
      exact (norm_sub_le _ _).trans (add_le_add (hx ▸ hb _) (hy ▸ hb _))
    · filter_upwards [ae_all_iff.mpr hu,hv,h j] with x hx hy hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with n hn
      exact hy.trans ((congrArg b hn.symm).trans (hx n).symm)
  · intro f g hf hg
    simpa only [map_add] using hf.add hg
end Witness

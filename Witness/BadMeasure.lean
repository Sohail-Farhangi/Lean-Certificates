module
public import Witness.Profiles
/-! Convergence of the exceptional measures detects the zero limit. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped Topology
variable {X : Type*} [MeasurableSpace X] {T : Dyn X}

theorem bad_error (T : Dyn X) {x : Lp ℂ 2 T.measure} {f : X → ℂ}
    (hx : ⇑x =ᵐ[T.measure] f) (g : ZZ) (z : ℂ) :
    ⇑(T.koopmanRep g x - z • x) =ᵐ[T.measure] (fun a => f (T.act g a) - z * f a) := by
  filter_upwards [Lp.coeFn_sub (T.koopmanRep g x) (z • x), Lp.coeFn_smul z x,
    koop_ae T g x, hx, (T.preserves g).quasiMeasurePreserving.ae_eq_comp hx] with a ha hb hc hd he
  change x (T.act g a) = f (T.act g a) at he
  change T.koopmanRep g x a = x (T.act g a) at hc
  rw [ha]
  change T.koopmanRep g x a - (z • x) a = _
  rw [hb,hc,he,← hd]
  rfl

theorem bad_measure (T : Dyn X) {u : ℕ → Lp ℂ 2 T.measure} {f : ℕ → X → ℂ}
    (hu : ∀ i, ⇑(u i) =ᵐ[T.measure] f i) (g : ℕ → ZZ) (z : ℕ → ℂ) :
    TendstoInMeasure T.measure (fun i => ⇑(T.koopmanRep (g i) (u i) - z i • u i))
      atTop ⇑(0 : Lp ℂ 2 T.measure) ↔
    (∀ δ : ℝ, 0 < δ → Tendsto (fun i => T.measure.real (Bad T (f i) (g i) (z i) δ))
      atTop (𝓝 0)) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  apply forall_congr'
  intro δ
  apply forall_congr'
  intro _
  apply tendsto_congr'
  refine .of_forall fun i => ?_
  apply measureReal_congr
  filter_upwards [bad_error T (hu i) (g i) (z i),Lp.coeFn_zero ℂ 2 T.measure] with a ha hb
  apply propext
  simp only [Bad,mem_ofPred_eq,ha,hb,Pi.zero_apply,sub_zero]
end Witness

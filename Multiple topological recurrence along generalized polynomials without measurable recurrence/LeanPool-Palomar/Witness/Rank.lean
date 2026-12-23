module
public import Witness.Kronecker
/-! A nontrivial limiting involution rules out discrete spectrum. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory MeasurableSpace Set
variable {X : Type*} [m : MeasurableSpace X] {T : Dyn X} {J : X → X} {S : Set ℕ}

theorem eigen_of_ae {f : X → ℂ} (hf : MemLp f 2 T.measure) {z : ℂ} (hz : ‖z‖ = 1)
    (he : ∀ᵐ x ∂T.measure, f (T.act step x) = z * f x) :
    Eigen T.koopmanRep (hf.toLp f) := by
  refine ⟨z,hz,?_⟩
  apply Lp.ext
  filter_upwards [koop_ae T step (hf.toLp f),
    (T.preserves step).quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp,he,
    Lp.coeFn_smul z (hf.toLp f),hf.coeFn_toLp] with x h1 h2 h3 h4 h5
  exact (h1.trans h2).trans (h3.trans ((congrArg (z * ·) h5.symm).trans h4.symm))

theorem StrongFlip.trivial_on_discrete {hm : MeasurePreserving J T.measure T.measure}
    {hi : Function.Involutive J}
    (h : StrongFlip T.koopmanRep (pull hm hi) S) (hr : ColorReturns S)
    (hd : DiscreteSpectrum T) {A : Set X} (ha : MeasurableSet A) :
    ∀ᵐ x ∂T.measure, J x ∈ A ↔ x ∈ A := by
  have hs : @MeasurableSet X (generateFrom (characterSets T)) A := by
    rw [← show m = _ from hd]
    exact ha

  refine generateFrom_induction (characterSets T)
    (fun B _ => ∀ᵐ x ∂T.measure, J x ∈ B ↔ x ∈ B) ?_ ?_ ?_ ?_ A hs
  · rintro _ ⟨f,z,hf,h1,hz,he,B,_,rfl⟩ _
    have hf₂ : MemLp f 2 T.measure := MemLp.of_bound hf.aestronglyMeasurable 1
      (.of_forall fun x => (h1 x).le)
    have hfix := h.fixed hr (eigen_of_ae hf₂ hz he)
    have hJ := pull_ae hm hi (hf₂.toLp f)
    rw [hfix] at hJ
    have e : f ∘ J =ᵐ[T.measure] f :=
      (hm.quasiMeasurePreserving.ae_eq_comp hf₂.coeFn_toLp).symm.trans
        (hJ.symm.trans hf₂.coeFn_toLp)
    filter_upwards [e] with x hx
    change (f ∘ J) x ∈ B ↔ f x ∈ B
    rw [hx]
  · exact .of_forall fun _ => Iff.rfl
  · exact fun _ _ ht => ht.mono fun _ e => not_congr e
  · intro t _ ht
    filter_upwards [ae_all_iff.mpr ht] with x hx
    simp only [mem_iUnion,hx]

theorem StrongFlip.not_discrete {hm : MeasurePreserving J T.measure T.measure}
    {hi : Function.Involutive J}
    (h : StrongFlip T.koopmanRep (pull hm hi) S) (hr : ColorReturns S)
    {A : Set X} (ha : MeasurableSet A) (hJ : ∀ x, J x ∈ A ↔ x ∉ A) :
    ¬ DiscreteSpectrum T := by
  intro hd
  obtain ⟨x,hx⟩ := (h.trivial_on_discrete hr hd ha).exists
  have e := hJ x
  tauto
end Witness

module
public import Katznelson.ReadConclusion

/-! The trigger tail controls both the eventual profile and every clopen finite-prefix approximation. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : ProbabilityMeasure X} {b : ℕ → X → Profile}
    {γ : ℕ → ℝ≥0∞}

def stableFrom (b : ℕ → X → Profile) (i : ℕ) :=
  {x | ∀ j ≥ i, b j x = b i x}

def Settles (b : ℕ → X → Profile) (p : Profile) (μ : ProbabilityMeasure X) :=
  ∀ᵐ x ∂(μ : Measure X), ∀ᶠ i in atTop, b i x = p

theorem ae_stable (h : Tendsto γ atTop (𝓝 0))
    (hs : ∀ i, (μ : Measure X) (stableFrom b i)ᶜ ≤ γ i) :
    ∀ᵐ x ∂(μ : Measure X), ∃ i, x ∈ stableFrom b i := by
  apply ae_iff.mpr
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds h ?_)
  filter_upwards with i
  refine (measure_mono ?_).trans (hs i)
  intro x hx h'
  exact hx ⟨i,h'⟩

theorem Settles.bound {p : Profile} (h : Settles b p μ) (i : ℕ) :
    (μ : Measure X) {x | b i x ≠ p} ≤ (μ : Measure X) (stableFrom b i)ᶜ := by
  apply measure_mono_ae
  filter_upwards [h] with x hx ha hi
  obtain ⟨j,hj,hk⟩ := (hx.and (eventually_ge_atTop i)).exists
  exact ha ((hi j hk).symm.trans hj)

theorem fixed_profile {p : Profile} (h : Tendsto γ atTop (𝓝 0))
    (hs : ∀ i, (μ : Measure X) (stableFrom b i)ᶜ ≤ γ i)
    (ht : ∀ i, (μ : Measure X) {x | b i x ≠ p} ≤ γ i) : Settles b p μ := by
  apply ae_iff.mpr
  have e := h.add h
  rw [add_zero] at e
  refine nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto tendsto_const_nhds e ?_)
  filter_upwards with i
  refine (measure_mono ?_).trans ((measure_union_le _ _).trans (add_le_add (hs i) (ht i)))
  intro x hx
  by_contra hv
  have hf : x ∈ stableFrom b i := not_not.mp (not_or.mp hv).1
  have hp : b i x = p := not_not.mp (not_or.mp hv).2
  apply hx
  filter_upwards [eventually_ge_atTop i] with j hj
  exact (hf j hj).trans hp


variable [TopologicalSpace X] [BorelSpace X] {T : System X}

omit [BorelSpace X] in
theorem null_or_full (h : T.ErgodicLaw μ) {s : Set X} (hm : MeasurableSet s)
    (he : ∀ j, (T j) ⁻¹' s =ᵐ[(μ : Measure X)] s) :
    ∀ᵐ x ∂(μ : Measure X), ∀ᵐ y ∂(μ : Measure X), x ∈ s ↔ y ∈ s := by
  rcases h.2 s hm he with hz|hz
  · have e : ∀ᵐ x ∂(μ : Measure X), x ∉ s := by simpa [ae_iff] using hz
    filter_upwards [e] with x hx
    filter_upwards [e] with y hy
    simp [hx,hy]
  have e : ∀ᵐ x ∂(μ : Measure X), x ∈ s := hz
  filter_upwards [e] with x hx
  filter_upwards [e] with y hy
  simp [hx,hy]

theorem bit_event (hb : ∀ i, Continuous (b i)) (k : ℕ) :
    MeasurableSet {x | ∀ᶠ i in atTop, b i x k = true} := by
  have eq : {x | ∀ᶠ i in atTop, b i x k = true} =
      ⋃ n : ℕ, ⋂ i ≥ n, {x | b i x k = true} := by
    ext x
    simp [eventually_atTop]
  rw [eq]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iInter fun i =>
    MeasurableSet.iInter fun _ => ((isClosed_singleton (x:=true)).preimage
      ((continuous_apply k).comp (hb i))).measurableSet


def FixedTail (b : ℕ → X → Profile) (T : System X) (μ : ProbabilityMeasure X) :=
  ∀ j, ∀ᵐ x ∂(μ : Measure X), ∀ᶠ i in atTop, b i (T j x) = b i x

theorem eventual_label {S : Set Profile} (hb : ∀ i, Continuous (b i))
    (hs : ∀ i x, b i x ∈ S) (he : T.ErgodicLaw μ)
    (ht : ∀ᵐ x ∂(μ : Measure X), ∃ i, x ∈ stableFrom b i)
    (hw : FixedTail b T μ) : ∃ p ∈ S, Settles b p μ := by
  let U (k : ℕ) := {x | ∀ᶠ i in atTop, b i x k = true}
  have inv (k : ℕ) (j : ℤ) : T j ⁻¹' U k =ᵐ[(μ : Measure X)] U k := by
    filter_upwards [hw j] with x hx
    apply propext
    exact eventually_congr (hx.mono fun i h => by rw [h])
  have hh : ∀ᵐ x ∂(μ : Measure X), ∀ k : ℕ,
      ∀ᵐ y ∂(μ : Measure X), x ∈ U k ↔ y ∈ U k :=
    ae_all_iff.mpr fun k => null_or_full he (bit_event hb k) (inv k)
  have bit {x i} (h : x ∈ stableFrom b i) (k : ℕ) : x ∈ U k ↔ b i x k = true := by
    constructor
    · intro e
      obtain ⟨n,hn,hn'⟩ := ((show ∀ᶠ n in atTop, b n x k = true from e).and
        (eventually_ge_atTop i)).exists
      rwa [h n hn'] at hn
    intro e
    change ∀ᶠ n in atTop, b n x k = true
    filter_upwards [eventually_ge_atTop i] with n hn
    rwa [h n hn]
  obtain ⟨x,⟨i,hx⟩,hx'⟩ := (ht.and hh).exists
  refine ⟨b i x,hs _ _,?_⟩
  have ht' := ae_all_iff.mpr hx'
  filter_upwards [ht,ht'] with y hy hy'
  obtain ⟨j,hj⟩ := hy
  have eq : b j y = b i x := by
    funext k
    have h := (bit hj k).symm.trans ((hy' k).symm.trans (bit hx k))
    revert h
    cases b j y k <;> cases b i x k <;> simp
  filter_upwards [eventually_ge_atTop j] with n hn
  exact (hj n hn).trans eq

end Katznelson.Reading
end

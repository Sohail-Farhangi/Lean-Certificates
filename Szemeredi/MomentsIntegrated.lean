module

public import Szemeredi.MomentsUnit

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
open Set MeasurableSpace
open TopologicalSpace
namespace Szemeredi.Moments.Sections

variable {Ω T I : Type*} [MeasurableSpace Ω] [MeasurableSpace T]
  {τ : Measure T} [IsProbabilityMeasure τ]


variable [Fintype I]

def block (τ : Measure T) (a : I → Ω × T → ℝ) (x : Ω) : ℝ :=
  ∫ t, ∏ i, a i (x,t) ∂τ

omit [MeasurableSpace Ω] in
theorem block_bound {f : I → Ω × T → ℝ}
    (hf : ∀ i z, ‖f i z‖ ≤ 1) (x : Ω) : ‖block τ f x‖ ≤ 1 :=
  (norm_integral_le_of_norm_le_const (μ := τ) (f := fun t => ∏ i, f i (x,t))
    (Eventually.of_forall fun t => prod_bound _ (fun i => hf i (x,t)))).trans
    (by simp)

theorem block_meas (τ : Measure T) [IsProbabilityMeasure τ]
    {f : I → Ω × T → ℝ} (hf : ∀ i, Measurable (f i)) : Measurable (block τ f) :=
  (prod_meas _ hf).stronglyMeasurable.integral_prod_right'.measurable

theorem factorization (τ : Measure T) [IsProbabilityMeasure τ]
    {f : I → Ω × T → ℝ} (hf : ∀ i, Measurable (f i)) (hb : ∀ i z, ‖f i z‖ ≤ 1) (x : Ω) :
    block τ f x = avg τ (fun i => encode τ (hf i) (hb i) x) := by
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => encode_ae τ (hf i) (hb i) x] with t ht
  exact Finset.prod_congr rfl fun i _ => (ht i).symm

variable {Λ J : Type*} [ml : MeasurableSpace Λ] [Fintype J]
  {ρ ω : Measure Λ} [IsProbabilityMeasure ρ] [IsProbabilityMeasure ω]
  [CountablyGenerated T]

open ProbabilityTheory Seeds

/-- A zero relation between integrated products transfers to another
coupling. Each pair of sections can be an arbitrary local measurable
function of its own set of independent seeds, with a shared integration
variable. The alternate coupling need agree only on these local fields. -/
theorem transfer_block (m : J → MeasurableSpace Λ) (cg : ∀ j, @CountablyGenerated Λ (m j))
    (hm : ∀ j, m j ≤ ml) (hi : iIndep m ρ)
    (K : I → Set J) (he : ∀ i A, MeasurableSet[localField m (K i)] A → ω A = ρ A)
    {f g : I → Λ × T → ℝ}
    (hf : ∀ i, Measurable[(localField m (K i)).prod inferInstance] (f i))
    (hg : ∀ i, Measurable[(localField m (K i)).prod inferInstance] (g i))
    (bf : ∀ i z, ‖f i z‖ ≤ 1) (bg : ∀ i z, ‖g i z‖ ≤ 1)
    (h : block τ f =ᵐ[ρ] block τ g) : block τ f =ᵐ[ω] block τ g := by
  let _ : MeasurableSpace (Vec τ) := borel (Vec τ)
  have : BorelSpace (Vec τ) := ⟨rfl⟩
  have : SecondCountableTopology (Vec τ) := vec_second τ
  let F (i : I) := @encode Λ T (localField m (K i)) _ τ _ _ (hf i) (bf i)
  let G (i : I) := @encode Λ T (localField m (K i)) _ τ _ _ (hg i) (bg i)
  let z (i : I) (x : Λ) := (F i x, G i x)
  have hz (i : I) : Measurable[localField m (K i)] (z i) := by
    let _ : MeasurableSpace Λ := localField m (K i)
    exact (encode_meas τ (hf i) (bf i)).prodMk (encode_meas τ (hg i) (bg i))
  let C := {a : I → Vec τ × Vec τ | avg τ (fun i => (a i).1) = avg τ (fun i => (a i).2)}
  have hc : IsClosed C := isClosed_eq
    (avg_continuous.comp (continuous_pi fun i => (continuous_apply i).fst))
    (avg_continuous.comp (continuous_pi fun i => (continuous_apply i).snd))
  have e (x : Λ) : (fun i => z i x) ∈ C ↔ block τ f x = block τ g x := by
    have ef : block τ f x = avg τ (fun i => F i x) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr fun i => @encode_ae Λ T (localField m (K i)) _ τ _ _ (hf i) (bf i) x] with t ht
      exact Finset.prod_congr rfl fun i _ => (ht i).symm
    have eg : block τ g x = avg τ (fun i => G i x) := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr fun i => @encode_ae Λ T (localField m (K i)) _ τ _ _ (hg i) (bg i) x] with t ht
      exact Finset.prod_congr rfl fun i _ => (ht i).symm
    rw [ef, eg]
    rfl
  have ht := transfer_closed m cg hm hi K he (Y := fun _ => Vec τ × Vec τ)
    z hz hc (h.mono fun x hx => (e x).mpr hx)
  exact ht.mono fun x hx => (e x).mp hx

end Szemeredi.Moments.Sections

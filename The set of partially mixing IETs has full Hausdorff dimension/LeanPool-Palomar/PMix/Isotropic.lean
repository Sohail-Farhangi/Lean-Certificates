module

public import PMix.WordLarge
public import PMix.RecoverMinor
public import PMix.MinorGrowth

/-! # Stationary flags are isotropic

For every word the unnormalized blade is usually large. If a positive
mass of the normalized flags had pairing bounded away from zero, some
word of every length would keep at least this much mass in that event,
contradicting the exact scaling law for the pairing.
-/
@[expose] public section
noncomputable section
open Matrix MeasureTheory Set PMix.Window
open scoped Matrix
namespace PMix.Wedge

variable {k : ℕ} {δ : ℝ} {J : Square k} {ι : Type*} [Fintype ι]
    {A : ι → Square k} {L : WalkLaw ι (Flag k δ)}
    {μ : Measure (Flag k δ)} [IsProbabilityMeasure μ]

def link (J : Square k) (z : Flag k δ) := pair J (transverseRow z) (first z)

theorem link_cont (J : Square k) (δ : ℝ) : Continuous (link (δ := δ) J) := by
  have hp := first_cont k δ
  have hv := (row_cont J).comp (transverse_cont k δ)
  unfold link pair dotProduct
  exact continuous_finsetSum _ fun i _ ↦
    ((continuous_apply i).comp hv).mul ((continuous_apply i).comp hp)

theorem small_preimage {M : Square k} (hJ : Jᵀ = -J) (hm : Admissible δ M)
    (hs : Preserves J M) {a ε C : ℝ} (ha : 0 < a) (he : 0 < ε)
    (hb : ∀ z : Flag k δ, |link J z| ≤ C)
    (hh : C / a / ε < ‖minors M‖) :
    advance hm ⁻¹' {z | a ≤ |link J z|} ⊆ {z | growsOn M ε z}ᶜ := by
  intro z hz hg
  change a ≤ |pair J (tangent M z.1.1 z.1.2) (lead M z.1.1)| at hz
  have hc := z.2.1.cross_image hm
  rw [z.2.1.scale_pair hJ hm hs,abs_mul,abs_of_pos (inv_pos.mpr hc),le_inv_mul_iff₀ hc] at hz
  rw [div_lt_iff₀ he,mul_comm _ ε,div_lt_iff₀ ha] at hh
  exact hh.not_ge ((mul_le_mul_of_nonneg_right hg ha.le).trans (hz.trans (hb z)))

variable [NeZero k]

theorem link_null (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) (h : Separating A)
    (hJ : Jᵀ = -J) (hu : IsUnit J) (ht : Transverse J)
    (hδ : 0 < δ) (hd : δ * k ≤ 1)
    (hs : ∀ i, Preserves J (A i)) (hg : ∀ i j, 2 ≤ total ((A i).row j))
    {a : ℝ} (ha' : 0 < a) : μ {z | a ≤ |link J z|} = 0 := by
  let s := {z : Flag k δ | a ≤ |link J z|}
  have hm : MeasurableSet s := (isClosed_le continuous_const (link_cont J δ).abs).measurableSet
  by_contra hn
  have hp : 0 < μ.real s := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨ε,hε,hg'⟩ := recover_minor hL hA ha h (show 1 - μ.real s < 1 by linarith)
  obtain ⟨C,hC⟩ := (isCompact_range (link_cont J δ).abs).bddAbove
  obtain ⟨n,hn'⟩ := minors_words hJ hu ht hδ hd hA hs hg (C / a / ε)
  obtain ⟨w,hw,hw'⟩ := word_large hL hA ha hm n
  have ht' := small_preimage hJ (Admissible.words hA w) (Preserves.words hs w)
    ha' hε (fun z ↦ hC ⟨z,rfl⟩) (hn' _ hw)
  have he := hw'.trans (measureReal_mono ht' (measure_ne_top _ _))
  have hh := hg' (multiply A w)
  rw [probReal_compl_eq_one_sub (growsOn_meas _ _ _)] at he
  linarith only [he,hh]

theorem link_zero (hL : L.push μ = μ) (hA : ∀ i, Admissible δ (A i))
    (ha : ∀ i, L.move i = advance (hA i)) (h : Separating A)
    (hJ : Jᵀ = -J) (hu : IsUnit J) (ht : Transverse J)
    (hδ : 0 < δ) (hd : δ * k ≤ 1)
    (hs : ∀ i, Preserves J (A i)) (hg : ∀ i j, 2 ≤ total ((A i).row j)) :
    ∀ᵐ z ∂μ, link J z = 0 := by
  have hn : ∀ n : ℕ, ∀ᵐ z ∂μ, ¬ (1/((n:ℝ)+1) ≤ |link J z|) := by
    intro n
    rw [ae_iff]
    simp only [not_not]
    exact link_null hL hA ha h hJ hu ht hδ hd hs hg (by positivity)
  filter_upwards [ae_all_iff.mpr hn] with z hz
  by_contra he
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr he)
  exact hz n hn.le

end PMix.Wedge

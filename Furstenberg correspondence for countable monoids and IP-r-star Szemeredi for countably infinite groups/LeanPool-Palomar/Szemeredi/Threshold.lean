module
public import Szemeredi.Results

/-! # Fixed thresholds and an unconditional all-length density range -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace Szemeredi
universe u v
attribute [local instance] Ultrafilter.mul
variable {k : ℕ} {δ b : ℝ}

/-- A fixed return on the increasing words alone gives a larger uniform
threshold and therefore a positive density at the originally specified b. -/
theorem densityRankAt (h : WordReturn k δ b) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem k G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) := by
  obtain ⟨r,hr,t,ht,hu⟩ := uniformIPAt.{u,v} h
  refine ⟨r,hr,?_⟩
  intro G _ _ X _ P A hA hm
  have hi : IPstar r (above (P.corr A) t) := hu G X P A hA hm
  refine ⟨hi.mono (above_anti _ ht.le),?_⟩
  have hd := density_common (show HasOrbitLaw (P.corr A) from P.invariant_orbit_law A hA)
    {1} hr ht (by rwa [common_one])
  rwa [common_one] at hd

def pairLower (k : ℕ) (d : ℝ) : ℝ := d - k*(d - d^2)

theorem pairLower_mono {d : ℝ} (hd : δ ≤ d) (hδ : 0 ≤ δ)
    (hn : (k:ℝ)*(1-δ) ≤ 1) : pairLower k δ ≤ pairLower k d := by
  have h (t : ℝ) : pairLower k t = t * (1 - k*(1-t)) := by unfold pairLower; ring
  rw [h,h]
  exact mul_le_mul hd (sub_le_sub_left (mul_le_mul_of_nonneg_left
    (sub_le_sub_left hd _) (Nat.cast_nonneg _)) _) (sub_nonneg.mpr hn) (hδ.trans hd)

/-- A quantitative specialization of the word return criterion. -/
theorem wordReturn_of_limit {L : ℝ} (hb : b < L)
    (h : ∀ (μ : ProbabilityMeasure (ShiftSpace k)), ShiftInvariant μ →
      δ ≤ (μ : Measure _).real (mainEvent k) → ∀ p : Ultrafilter Gamma, p*p = p →
      ∃ c : ℝ, L ≤ c ∧ Tendsto
        (fun g => (μ : Measure _).real (cornerEvent k g)) p (𝓝 c)) :
    WordReturn k δ b := by
  intro μ hi hm
  obtain ⟨p,hp,hw⟩ := Hindman.exists_idempotent_ultrafilter_le_FP
    (FreeGroup.of : Stream' Gamma)
  obtain ⟨c,hc,ht⟩ := h μ hi hm p hp
  obtain ⟨g,hg,he⟩ := (hw.and (ht.eventually (lt_mem_nhds (hb.trans_le hc)))).exists
  obtain ⟨n,l,hl,hn,hp'⟩ := finite_word_of_stream hg
  change (l.map FreeGroup.of).prod = g at hp'
  exact ⟨n,l,hl,hn,by rw [hp']; exact he⟩

theorem highDensityWord (hδ : 0 ≤ δ) (hn : (k:ℝ)*(1-δ) ≤ 1)
    (hb : b < pairLower k δ) : WordReturn k δ b := by
  apply wordReturn_of_limit hb
  intro μ hi hm p hp
  obtain ⟨c,hc,ht⟩ := (symbolicSystem hi).idempotent_bound
    (isClopen_mainEvent k).isClosed.measurableSet p hp
  refine ⟨c,(pairLower_mono hm hδ hn).trans hc,?_⟩
  have he : (symbolicSystem hi).corr (mainEvent k) =
      fun g => (μ : Measure _).real (cornerEvent k g) := by
    funext g
    rw [PSystem.corr,symbolic_corner]
    rfl
  rwa [he] at ht

/-- Full IP rank and density at every strict threshold below δ² when k=1. -/
theorem sharp_one (hδ : 0 < δ) (hb : b < δ^2) :
    ∃ r : ℕ, 0 < r ∧ ∀ (G : Type u) [Group G] [Countable G]
      (X : Type v) [MeasurableSpace X] (P : PSystem 1 G X) (A : Set X),
      MeasurableSet A → δ ≤ P.μ.real A →
      IPstar r (above (P.corr A) b) ∧ lower r ≤ dmp (above (P.corr A) b) := by
  apply densityRankAt
  apply highDensityWord hδ.le
  · simp [hδ.le]
  · simpa [pairLower] using hb

/-- The one-sequence condition for every positive mass lower bound suffices
for the mixed property, including a common threshold for all block orders. -/
theorem mixed_of_words (h : ∀ δ : ℝ, 0 < δ → WordReturn k δ 0)
    (δ : ℝ) (hδ : 0 < δ) : UniformMixed.{u,v} k δ := by
  exact mixed_reduction_words h (orbit_laws k) δ hδ

theorem words_iff_mixed (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → WordReturn k δ 0) ↔
      (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) := by
  refine ⟨fun h δ hd _ => mixed_of_words h δ hd, ?_⟩
  intro h δ hd μ hi hm
  exact symbolic_return (idempotent_of_mixed h) μ hi (hd.trans_le hm)

end Szemeredi

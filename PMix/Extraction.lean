module

public import PMix.FloorHits

/-! # Endpoint and subsequence criteria for the simultaneous property -/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology
namespace PMix

variable {T : ℝ → ℝ} {c β : ℝ}

/-- A pair of copies of the same letter gives one source set per floor.
The entire family, not a single floor, supplies the fixed lower bound. -/
theorem paired_floor_mass {n h : ℕ} {w e : ℝ} {F : ℕ → Set ℝ}
    (hd : Set.PairwiseDisjoint (↑(Finset.range h) : Set ℕ) F)
    (hm : ∀ i < h, MeasurableSet (F i))
    (hw : ∀ i < h, w ≤ μ.real (F i))
    (hpair : ∀ i < h, ∀ x ∈ F i, ∃ l : ℝ, x ∈ Ico l (l + e) ∧ T^[n] x ∈ Ico l (l + e)) :
    (h : ℝ) * w ≤ μ.real (nearSet T n e) := by
  have hU : (⋃ i ∈ Finset.range h, F i) ⊆ nearSet T n e := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨l, hl, hr⟩ := hpair i (Finset.mem_range.mp hi) x hx
    change dist (T^[n] x) x ≤ e
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [hl.1,hl.2,hr.1,hr.2]
  refine le_trans ?_ (measureReal_mono hU)
  rw [measureReal_biUnion_finset hd (fun i hi ↦ hm i (Finset.mem_range.mp hi))]
  simpa using Finset.sum_le_sum (s := Finset.range h)
    (fun i hi ↦ hw i (Finset.mem_range.mp hi))

/-- Repeated floors of uniformly positive combined mass, with arbitrarily
large separations at arbitrarily fine scales, exclude the zero endpoint. -/
theorem AttainsNear.of_paired_floors
    (h : ∀ e : ℝ, 0 < e → ∀ N : ℕ,
      ∃ (n k : ℕ) (F : ℕ → Set ℝ) (w : ℝ), N ≤ n ∧ c ≤ (k : ℝ) * w ∧
        Set.PairwiseDisjoint (↑(Finset.range k) : Set ℕ) F ∧
        (∀ i < k, MeasurableSet (F i)) ∧ (∀ i < k, w ≤ μ.real (F i)) ∧
        ∀ i < k, ∀ x ∈ F i, ∃ l : ℝ, x ∈ Ico l (l + e) ∧ T^[n] x ∈ Ico l (l + e)) :
    AttainsNear T c := by
  intro b hb e he N
  obtain ⟨n,k,F,w,hn,hc,hd,hm,hw,hpair⟩ := h e he N
  exact ⟨n,hn,(hb.trans_le hc).trans_le (paired_floor_mass hd hm hw hpair)⟩

/-- The two estimates needed after an extraction: a uniform initial
product bound, and the sharper bound using the actual alignment.
Each further subsequence, its limiting correlation and its alignment
can depend on the test pair and on the original sequence. -/
theorem simultaneous_of_extractions (hT : MeasurePreserving T μ μ)
    (hb : 0 < β) (hb' : β < 1) (hpos : ∃ a : ℝ, 0 < a ∧ AttainsNear T a)
    (h : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
      ∃ (ψ : ℕ → ℕ) (x r : ℝ), StrictMono ψ ∧
        Tendsto (fun j ↦ corr T A B (p (ψ j))) atTop (𝓝 x) ∧
        β * μ.real A * μ.real B ≤ x ∧
        AttainsNear T r ∧ (1 - r) * μ.real A * μ.real B ≤ x) :
    simultaneous T := by
  have hpm : PM T β := by
    apply PM.of_subsequences
    intro A B hA hB p hp
    obtain ⟨ψ,x,_,hψ,hx,hbnd,_⟩ := h A B hA hB p hp
    exact ⟨ψ,x,hψ,hx,hbnd⟩
  apply simultaneous_of_alignments hT ⟨β,hb,hb',hpm⟩ hpos
  intro A B hA hB x hx
  obtain ⟨p,hp,hpx⟩ := hx.tendsto_subseq
  obtain ⟨ψ,y,r,hψ,hy,_,ha,he⟩ := h A B hA hB p hp.tendsto_atTop
  exact ⟨r,ha,he.trans_eq (tendsto_nhds_unique hy (hpx.comp hψ.tendsto_atTop))⟩

end PMix

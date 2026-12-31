module

public import PMix.Consequences

/-! # Passing from subsequential bounds to PM and PR

For each test the desired estimate has only to hold along a further
subsequence of each escaping sequence. The further subsequence may depend
on that test. The original sequence witnessing PR must be fixed first.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped Topology
namespace PMix

variable {T : ℝ → ℝ} {α β : ℝ} {q : ℕ → ℕ} {A B : Set ℝ}

/-- The limit along the refinement need only exist and exceed the threshold. -/
def GoodRefinements (u : ℕ → ℝ) (r : ℝ) : Prop :=
  ∀ p : ℕ → ℕ, Tendsto p atTop atTop →
    ∃ (ψ : ℕ → ℕ) (x : ℝ), StrictMono ψ ∧
      Tendsto (fun j ↦ u (p (ψ j))) atTop (𝓝 x) ∧ r ≤ x

theorem GoodRefinements.le_of_cluster {u : ℕ → ℝ} {r x : ℝ}
    (h : GoodRefinements u r) (hx : MapClusterPt x atTop u) : r ≤ x := by
  obtain ⟨p, hp, hpx⟩ := hx.tendsto_subseq
  obtain ⟨ψ, y, hψ, hy, hle⟩ := h p hp.tendsto_atTop
  exact hle.trans_eq (tendsto_nhds_unique hy (hpx.comp hψ.tendsto_atTop))

theorem corr_liminf_iff_cluster (T : ℝ → ℝ) (A B : Set ℝ) (q : ℕ → ℕ) (r : ℝ) :
    r ≤ liminf (fun j ↦ corr T A B (q j)) atTop ↔
    ∀ x : ℝ, MapClusterPt x atTop (fun j ↦ corr T A B (q j)) → r ≤ x := by
  have hlo : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ corr T A B (q j)) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A B (q j))
  have hhi : IsCoboundedUnder (· ≥ ·) atTop (fun j ↦ corr T A B (q j)) :=
    isCoboundedUnder_ge_of_le _ (fun j ↦ corr_le T A B (q j))
  exact ⟨fun h _ hx ↦ h.trans (hx.liminf_le hlo),
    fun h ↦ h _ (MapClusterPt.liminf hhi hlo)⟩

theorem corr_liminf_iff_refinements (T : ℝ → ℝ) (A B : Set ℝ) (q : ℕ → ℕ) (r : ℝ) :
    r ≤ liminf (fun j ↦ corr T A B (q j)) atTop ↔
    GoodRefinements (fun j ↦ corr T A B (q j)) r := by
  rw [corr_liminf_iff_cluster]
  refine ⟨?_, fun h _ hx ↦ h.le_of_cluster hx⟩
  intro h p hp
  have hx : MapClusterPt _ atTop (fun j ↦ corr T A B (q (p j))) :=
    MapClusterPt.liminf
      (isCoboundedUnder_ge_of_le _ fun j ↦ corr_le T A B (q (p j)))
      (isBoundedUnder_of_eventually_ge (.of_forall fun j ↦ corr_nonneg T A B (q (p j))))
  obtain ⟨ψ, hψ, hlim⟩ := hx.tendsto_subseq
  refine ⟨ψ, _, hψ, hlim, h _ ?_⟩
  exact (show MapClusterPt _ (map p atTop) (fun j ↦ corr T A B (q j)) from by
    rw [mapClusterPt_def, map_map]
    exact hx).mono hp

theorem pm_iff_cluster :
    PM T α ↔ ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      ∀ x : ℝ, MapClusterPt x atTop (corr T A B) → α * μ.real A * μ.real B ≤ x := by
  unfold PM
  exact forall_congr' (fun A ↦ forall_congr' (fun B ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ corr_liminf_iff_cluster T A B id _))

theorem pr_iff_cluster :
    PR T β ↔ ∃ q : ℕ → ℕ, Tendsto q atTop atTop ∧
      ∀ A : Set ℝ, MeasurableSet A → ∀ x : ℝ,
        MapClusterPt x atTop (fun j ↦ corr T A A (q j)) → β * μ.real A ≤ x := by
  unfold PR
  simp only [corr_liminf_iff_cluster]

theorem PM.of_subsequences
    (h : ∀ A B : Set ℝ, MeasurableSet A → MeasurableSet B →
      GoodRefinements (corr T A B) (α * μ.real A * μ.real B)) : PM T α :=
  fun A B hA hB ↦ (corr_liminf_iff_refinements T A B id _).mpr (h A B hA hB)

theorem PR.of_subsequences (hq : Tendsto q atTop atTop)
    (h : ∀ A : Set ℝ, MeasurableSet A →
      GoodRefinements (fun j ↦ corr T A A (q j)) (β * μ.real A)) : PR T β :=
  ⟨q, hq, fun A hA ↦ (corr_liminf_iff_refinements T A A q _).mpr (h A hA)⟩

end PMix

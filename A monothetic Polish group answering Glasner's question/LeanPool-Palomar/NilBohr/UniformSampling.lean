module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Real-parameter meshes and shell sampling

Analytic ingredients in Lemma 3.5 of Alweiss--Farhangi,
arXiv:2610.16605v4. The mesh parameter is a positive real number, not
an integer. The shell argument keeps a strict margin from boundaries.
-/

public section

namespace NilBohr

/-- A point within a quarter-shell of its midpoint has the expected shell index. -/
theorem floor_eq_of_near_shell_midpoint (h y : ℝ) (hh : 0 < h) (z : ℤ)
    (hy : |y - ((z : ℝ) + 1 / 2) * h| < h / 4) :
    Int.floor (y / h) = z := by
  obtain ⟨hlo, hhi⟩ := abs_lt.mp hy
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ hh).mpr
    nlinarith
  · apply (div_lt_iff₀ hh).mpr
    nlinarith

/-- The lower integer mesh approximates every point of `[0,1]`, including
the right endpoint, for an arbitrary positive real mesh parameter. -/
theorem floor_mesh_approximation (T u : ℝ) (hT : 0 < T)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    let j := Nat.floor (T * u)
    j ≤ Nat.floor T ∧ (j : ℝ) / T ∈ Set.Icc (0 : ℝ) 1 ∧
      |(j : ℝ) / T - u| < 1 / T := by
  let j := Nat.floor (T * u)
  have hjlo : (j : ℝ) ≤ T * u := Nat.floor_le (mul_nonneg hT.le hu.1)
  have hjhi : T * u < (j : ℝ) + 1 := Nat.lt_floor_add_one (T * u)
  have hju : (j : ℝ) / T ≤ u := (div_le_iff₀ hT).mpr (by nlinarith)
  refine ⟨Nat.floor_mono (by nlinarith [hu.2]), ⟨by positivity, hju.trans hu.2⟩, ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hju)]
  calc
    u - (j : ℝ) / T = (T * u - (j : ℝ)) / T := by
      field_simp
    _ < 1 / T := div_lt_div_of_pos_right (by linarith) hT

/-- Uniform continuity on a compact family gives a single mesh threshold
which samples every shell midpoint available in that family. The conclusion
uses exact consecutive integer shell indices, which in particular covers
all residue colors modulo `r`. -/
theorem compact_family_samples_shell_midpoints {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (h : ℝ) (hh : 0 < h)
    (hmid : ∀ x ∈ K, ∃ z : ℤ, ∀ s : ℕ, s < r →
      ∃ u ∈ Set.Icc (0 : ℝ) 1, f x u = ((z : ℝ) + s + 1 / 2) * h) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  have huc := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc (h / 4) (by positivity)
  refine ⟨max 1 (1 / δ + 1), le_max_left _ _, ?_⟩
  intro x hx T hTlarge
  have hTone : 1 ≤ T := (le_max_left _ _).trans hTlarge
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one hTone
  have hTδ : 1 / δ < T := by
    have := (le_max_right 1 (1 / δ + 1)).trans hTlarge
    linarith
  have hmesh : 1 / T < δ := by
    apply (div_lt_iff₀ hT).mpr
    have hmul := (div_lt_iff₀ hδ).mp hTδ
    nlinarith
  obtain ⟨z, hz⟩ := hmid x hx
  refine ⟨z, ?_⟩
  intro s hs
  obtain ⟨u, hu, hvalue⟩ := hz s hs
  let j := Nat.floor (T * u)
  obtain ⟨hj, hju, hdist⟩ := floor_mesh_approximation T u hT hu
  refine ⟨j, hj, ?_⟩
  have hnear : |f x ((j : ℝ) / T) - f x u| < h / 4 := by
    have hh' := hclose (x, (j : ℝ) / T) ⟨hx, hju⟩ (x, u) ⟨hx, hu⟩
      (by
        simp only [Prod.dist_eq, dist_self, Real.dist_eq]
        rw [max_eq_right (abs_nonneg ((j : ℝ) / T - u))]
        exact hdist.trans hmesh)
    simpa only [Real.dist_eq] using hh'
  apply floor_eq_of_near_shell_midpoint h (f x ((j : ℝ) / T)) hh (z + s)
  simpa only [hvalue, Int.cast_add, Int.cast_natCast] using hnear

/-- Sufficient oscillation forces a continuous curve to pass through midpoints
of `r` consecutive shells. -/
theorem shell_midpoints_of_oscillation (f : ℝ → ℝ)
    (hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f u - f v|) :
    ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ t ∈ Set.Icc (0 : ℝ) 1,
      f t = ((z : ℝ) + s + 1 / 2) * h := by
  obtain ⟨u, hu, v, hv, huv⟩ := hvar
  have hordered : ∃ a ∈ Set.Icc (0 : ℝ) 1, ∃ b ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ f b - f a := by
    rcases le_total (f u) (f v) with hle | hle
    · refine ⟨u, hu, v, hv, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at huv
      linarith
    · exact ⟨v, hv, u, hu, by simpa only [abs_of_nonneg (sub_nonneg.mpr hle)] using huv⟩
  obtain ⟨a, ha, b, hb, hwidth⟩ := hordered
  let z : ℤ := Int.floor (f a / h) + 1
  have hz : (z : ℝ) = (Int.floor (f a / h) : ℝ) + 1 := by simp [z]
  have hfloor : (Int.floor (f a / h) : ℝ) * h ≤ f a :=
    (le_div_iff₀ hh).mp (Int.floor_le (f a / h))
  have hnext : f a < ((Int.floor (f a / h) : ℝ) + 1) * h :=
    (div_lt_iff₀ hh).mp (Int.lt_floor_add_one (f a / h))
  refine ⟨z, ?_⟩
  intro s hs
  have hsR : (s : ℝ) ≤ r := by exact_mod_cast hs.le
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlower : f a ≤ ((z : ℝ) + s + 1 / 2) * h := by
    rw [hz]
    have hpos := mul_nonneg (show (0 : ℝ) ≤ s + 1 / 2 by positivity) hh.le
    nlinarith
  have hupper : ((z : ℝ) + s + 1 / 2) * h ≤ f b := by
    rw [hz]
    have hsr := mul_le_mul_of_nonneg_right (show (s : ℝ) + 3 / 2 ≤ r + 2 by linarith) hh.le
    have hrr := mul_le_mul_of_nonneg_right (show (r : ℝ) + 2 ≤ 20 * r by linarith) hh.le
    nlinarith
  exact isPreconnected_Icc.intermediate_value ha hb hcont ⟨hlower, hupper⟩

/-- Abstract form of the analytic part of Lemma 3.5: every sufficiently fine
real-parameter mesh of every curve in the compact family hits `r` consecutive
shell indices. -/
theorem compact_family_uniform_shell_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∃ z : ℤ, ∀ s : ℕ, s < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) = z + s := by
  apply compact_family_samples_shell_midpoints K hK f hcont r h hh
  intro x hx
  have hg : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
  have hfx : ContinuousOn (f x) (Set.Icc (0 : ℝ) 1) :=
    hcont.comp hg.continuousOn (fun t ht => ⟨hx, ht⟩)
  exact shell_midpoints_of_oscillation (f x) hfx r hr h hh (hvar x hx)

/-- Any consecutive block of `r` integer shell indices contains every residue
class modulo `r`. -/
theorem consecutive_shell_indices_cover_residues (z : ℤ) (r : ℕ) (hr : 0 < r)
    (c : ℕ) (hc : c < r) :
    ∃ s : ℕ, s < r ∧ (z + s) % (r : ℤ) = (c : ℤ) := by
  let s : ℕ := (((c : ℤ) - z) % (r : ℤ)).toNat
  have hrZ : (0 : ℤ) < r := by exact_mod_cast hr
  have hnonneg : 0 ≤ ((c : ℤ) - z) % (r : ℤ) := Int.emod_nonneg _ hrZ.ne'
  have hs : s < r := (Int.toNat_lt_of_ne_zero hr.ne').mpr (Int.emod_lt_of_pos _ hrZ)
  have hcast : (s : ℤ) = ((c : ℤ) - z) % (r : ℤ) := Int.toNat_of_nonneg hnonneg
  refine ⟨s, hs, ?_⟩
  rw [hcast, Int.add_emod_emod, add_sub_cancel, Int.emod_eq_of_lt]
  · exact Int.natCast_nonneg c
  · exact_mod_cast hc

/-- Full abstract all-color sampling statement of Lemma 3.5. The actual
polynomial family and the actual size function remain parameters, with
compactness, continuity, and the oscillation bound required explicitly. -/
theorem compact_family_uniform_all_color_sampling {X : Type*} [PseudoMetricSpace X]
    (K : Set X) (hK : IsCompact K) (f : X → ℝ → ℝ)
    (hcont : ContinuousOn (fun z : X × ℝ => f z.1 z.2)
      (K ×ˢ Set.Icc (0 : ℝ) 1))
    (r : ℕ) (hr : 1 ≤ r) (h : ℝ) (hh : 0 < h)
    (hvar : ∀ x ∈ K, ∃ u ∈ Set.Icc (0 : ℝ) 1, ∃ v ∈ Set.Icc (0 : ℝ) 1,
      20 * r * h ≤ |f x u - f x v|) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ x ∈ K, ∀ T : ℝ, T₀ ≤ T →
      ∀ c : ℕ, c < r → ∃ j : ℕ, j ≤ Nat.floor T ∧
        Int.floor (f x ((j : ℝ) / T) / h) % (r : ℤ) = (c : ℤ) := by
  obtain ⟨T₀, hT₀, hsample⟩ := compact_family_uniform_shell_sampling K hK f hcont r hr h hh hvar
  refine ⟨T₀, hT₀, ?_⟩
  intro x hx T hT c hc
  obtain ⟨z, hz⟩ := hsample x hx T hT
  obtain ⟨s, hs, hcolor⟩ := consecutive_shell_indices_cover_residues z r (by omega) c hc
  obtain ⟨j, hj, hindex⟩ := hz s hs
  exact ⟨j, hj, by rw [hindex]; exact hcolor⟩

end NilBohr

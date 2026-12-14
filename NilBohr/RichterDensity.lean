module

public import NilBohr.SequenceDensity
public import Mathlib.Topology.Sequences
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# Richter's multiplicative logarithmic density

The definition is equation (1.3) of Richter, arXiv:2507.00515v2:
take the supremum over increasing common-convergence subsequences of
logarithmic averages, followed by `liminf_a sup_b` of the limit at `a*b`.
Positive multipliers use `ℕ+`; the sample length at index `N` is `N+1`.
-/

@[expose] public section
noncomputable section

namespace NilBohr.RichterDensity

open Filter GeneralDensity
open scoped BigOperators Topology

def logarithmicNormalizer (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range (N + 1), 1 / (n + 1 : ℝ)

def logarithmicAverage (A : Set ℕ) (m : ℕ+) (N : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ Finset.range (N + 1),
    if (m : ℕ) * (n + 1) ∈ A then 1 / (n + 1 : ℝ) else 0) /
      logarithmicNormalizer N

theorem logarithmicNormalizer_pos (N : ℕ) : 0 < logarithmicNormalizer N := by
  have h := Finset.single_le_sum
    (s := Finset.range (N + 1)) (f := fun n : ℕ => 1 / (n + 1 : ℝ))
    (fun n hn => by positivity) (show 0 ∈ Finset.range (N + 1) by simp)
  norm_num at h
  exact lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) (by simpa [logarithmicNormalizer] using h)

theorem logarithmicAverage_nonneg (A : Set ℕ) (m : ℕ+) (N : ℕ) :
    0 ≤ logarithmicAverage A m N := by
  unfold logarithmicAverage
  apply div_nonneg _ (logarithmicNormalizer_pos N).le
  apply Finset.sum_nonneg
  intro n hn
  split_ifs <;> positivity

theorem logarithmicAverage_le_one (A : Set ℕ) (m : ℕ+) (N : ℕ) :
    logarithmicAverage A m N ≤ 1 := by
  unfold logarithmicAverage
  apply (div_le_iff₀ (logarithmicNormalizer_pos N)).mpr
  rw [one_mul]
  apply Finset.sum_le_sum
  intro n hn
  split_ifs
  · exact le_rfl
  · positivity

@[simp] theorem logarithmicAverage_empty (m : ℕ+) (N : ℕ) :
    logarithmicAverage ∅ m N = 0 := by simp [logarithmicAverage]

@[simp] theorem logarithmicAverage_univ (m : ℕ+) (N : ℕ) :
    logarithmicAverage Set.univ m N = 1 := by
  unfold logarithmicAverage
  simp only [Set.mem_univ, ite_true]
  change logarithmicNormalizer N / logarithmicNormalizer N = 1
  exact div_self (logarithmicNormalizer_pos N).ne'

theorem logarithmicAverage_complement_sum {r : ℕ} (c : ℕ → Fin r)
    (m : ℕ+) (N : ℕ) :
    ∑ e : Fin r, logarithmicAverage {n | c n ≠ e} m N = (r : ℝ) - 1 := by
  classical
  have hpoint : ∀ n : ℕ,
      (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) =
        ((r : ℝ) - 1) * (1 / (n + 1 : ℝ)) := by
    intro n
    have hsplit :
        (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) +
        (∑ e : Fin r, if c ((m : ℕ) * (n + 1)) = e then 1 / (n + 1 : ℝ) else 0) =
        ∑ _e : Fin r, 1 / (n + 1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> simp_all
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsplit
    linarith
  unfold logarithmicAverage
  rw [← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [Set.mem_ofPred_eq]
  have hsum : (∑ n ∈ Finset.range (N + 1),
      ∑ e : Fin r, if c ((m : ℕ) * (n + 1)) ≠ e then 1 / (n + 1 : ℝ) else 0) =
      ∑ n ∈ Finset.range (N + 1), ((r : ℝ) - 1) * (1 / (n + 1 : ℝ)) :=
    Finset.sum_congr rfl (fun n _ => hpoint n)
  calc
    _ = (∑ n ∈ Finset.range (N + 1), ((r : ℝ) - 1) * (1 / (n + 1 : ℝ))) /
        logarithmicNormalizer N := by
      congr 1
      convert hsum using 1
      apply Finset.sum_congr rfl
      intro n hn
      apply Finset.sum_congr rfl
      intro e he
      split_ifs <;> rfl
    _ = (((r : ℝ) - 1) * logarithmicNormalizer N) / logarithmicNormalizer N := by
      rw [← Finset.mul_sum]
      rfl
    _ = _ := mul_div_cancel_right₀ _ (logarithmicNormalizer_pos N).ne'

/-- A common-convergence subsequence for every positive multiplicative dilate. -/
structure LogarithmicProfile (A : Set ℕ) where
  sequence : ℕ → ℕ
  increasing : StrictMono sequence
  value : ℕ+ → ℝ
  nonneg : ∀ m, 0 ≤ value m
  le_one : ∀ m, value m ≤ 1
  converges : ∀ m, Tendsto (fun N => logarithmicAverage A m (sequence N))
    atTop (𝓝 (value m))

/-- The range fields impose no additional restriction on the subsequences
in Richter's definition: they follow from convergence itself. -/
def LogarithmicProfile.of_converges {A : Set ℕ} (φ : ℕ → ℕ)
    (hφ : StrictMono φ) (L : ℕ+ → ℝ)
    (hconv : ∀ m, Tendsto (fun N => logarithmicAverage A m (φ N)) atTop (𝓝 (L m))) :
    LogarithmicProfile A where
  sequence := φ
  increasing := hφ
  value := L
  nonneg m := ge_of_tendsto (hconv m)
    (Filter.Eventually.of_forall (fun N => logarithmicAverage_nonneg A m (φ N)))
  le_one m := le_of_tendsto (hconv m)
    (Filter.Eventually.of_forall (fun N => logarithmicAverage_le_one A m (φ N)))
  converges := hconv

/-- The class of subsequences in the density definition is nonempty for
every set: compactness handles all positive multipliers simultaneously. -/
theorem exists_logarithmicProfile (A : Set ℕ) : Nonempty (LogarithmicProfile A) := by
  let x : ℕ → (ℕ+ → ℝ) := fun N m => logarithmicAverage A m N
  have hcompact : IsCompact {f : ℕ+ → ℝ | ∀ m, f m ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hx : ∀ N, x N ∈ {f : ℕ+ → ℝ | ∀ m, f m ∈ Set.Icc 0 1} := by
    intro N m
    exact ⟨logarithmicAverage_nonneg _ _ _, logarithmicAverage_le_one _ _ _⟩
  obtain ⟨L, hL, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hx
  exact ⟨⟨φ, hφ, L, fun m => (hL m).1, fun m => (hL m).2,
    fun m => (tendsto_pi_nhds.mp hconv) m⟩⟩

def multiplesSup {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) : ℝ :=
  ⨆ b : ℕ+, p.value (a * b)

theorem multiplesSup_nonneg {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) :
    0 ≤ multiplesSup p a := by
  apply (p.nonneg (a * 1)).trans
  exact le_ciSup (f := fun b : ℕ+ => p.value (a * b))
    (⟨1, fun _ ⟨b, hb⟩ => hb ▸ p.le_one (a * b)⟩) 1

theorem multiplesSup_le_one {A : Set ℕ} (p : LogarithmicProfile A) (a : ℕ+) :
    multiplesSup p a ≤ 1 := ciSup_le (fun b => p.le_one (a * b))

def profileDensity {A : Set ℕ} (p : LogarithmicProfile A) : ℝ :=
  Filter.liminf (multiplesSup p) Filter.atTop

theorem profileDensity_nonneg {A : Set ℕ} (p : LogarithmicProfile A) :
    0 ≤ profileDensity p :=
  Filter.le_liminf_of_le
    (Filter.isCoboundedUnder_ge_of_le Filter.atTop (multiplesSup_le_one p))
    (Filter.Eventually.of_forall (multiplesSup_nonneg p))

theorem profileDensity_le_one {A : Set ℕ} (p : LogarithmicProfile A) :
    profileDensity p ≤ 1 := by
  have hb : Filter.IsBoundedUnder (· ≥ ·) Filter.atTop (multiplesSup p) :=
    Filter.isBoundedUnder_of ⟨0, multiplesSup_nonneg p⟩
  apply Filter.liminf_le_of_frequently_le
  · exact Filter.Eventually.frequently (Filter.Eventually.of_forall (multiplesSup_le_one p))
  · exact hb

/-- Richter's density, with all convergence requirements explicitly present. -/
def density (A : Set ℕ) : ℝ := ⨆ p : LogarithmicProfile A, profileDensity p

theorem profileDensity_le_density {A : Set ℕ} (p : LogarithmicProfile A) :
    profileDensity p ≤ density A :=
  le_ciSup ⟨1, fun _ ⟨q, hq⟩ => hq ▸ profileDensity_le_one q⟩ p

theorem density_nonneg (A : Set ℕ) : 0 ≤ density A := by
  obtain ⟨p⟩ := exists_logarithmicProfile A
  exact (profileDensity_nonneg p).trans (profileDensity_le_density p)

theorem density_le_one (A : Set ℕ) : density A ≤ 1 := by
  let : Nonempty (LogarithmicProfile A) := exists_logarithmicProfile A
  exact ciSup_le (fun p => profileDensity_le_one p)

@[simp] theorem density_empty : density ∅ = 0 := by
  apply le_antisymm _ (density_nonneg ∅)
  let : Nonempty (LogarithmicProfile ∅) := exists_logarithmicProfile ∅
  apply ciSup_le
  intro p
  have hv : ∀ m, p.value m = 0 := by
    intro m
    have hc := p.converges m
    simp only [logarithmicAverage_empty] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hm : multiplesSup p = fun _ => (0 : ℝ) := by
    funext a
    simp [multiplesSup, hv]
  simp [profileDensity, hm]

@[simp] theorem density_univ : density Set.univ = 1 := by
  apply le_antisymm (density_le_one _)
  obtain ⟨p⟩ := exists_logarithmicProfile Set.univ
  have hv : ∀ m, p.value m = 1 := by
    intro m
    have hc := p.converges m
    simp only [logarithmicAverage_univ] at hc
    exact tendsto_nhds_unique hc tendsto_const_nhds
  have hm : multiplesSup p = fun _ => (1 : ℝ) := by
    funext a
    simp [multiplesSup, hv]
  have hp : profileDensity p = 1 := by simp [profileDensity, hm]
  exact hp ▸ profileDensity_le_density p

/-- Compactness supplies one subsequence on which all dilates of every
color complement converge at once. No existence of these limits is assumed. -/
theorem common_logarithmic_limits {r : ℕ} (c : ℕ → Fin r) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ L : ℕ+ → Fin r → ℝ,
      (∀ m e, 0 ≤ L m e ∧ L m e ≤ 1) ∧
      (∀ m e, Tendsto (fun N => logarithmicAverage {n | c n ≠ e} m (φ N))
        atTop (𝓝 (L m e))) ∧
      ∀ m, ∑ e : Fin r, L m e = (r : ℝ) - 1 := by
  let x : ℕ → (ℕ+ × Fin r → ℝ) := fun N me =>
    logarithmicAverage {n | c n ≠ me.2} me.1 N
  have hcompact : IsCompact {f : ℕ+ × Fin r → ℝ | ∀ me, f me ∈ Set.Icc 0 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hx : ∀ N, x N ∈ {f : ℕ+ × Fin r → ℝ | ∀ me, f me ∈ Set.Icc 0 1} := by
    intro N me
    exact ⟨logarithmicAverage_nonneg _ _ _, logarithmicAverage_le_one _ _ _⟩
  obtain ⟨L, hL, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hx
  have hcoordinate : ∀ m e,
      Tendsto (fun N => logarithmicAverage {n | c n ≠ e} m (φ N))
        atTop (𝓝 (L (m, e))) := by
    intro m e
    exact (tendsto_pi_nhds.mp hconv) (m, e)
  refine ⟨φ, hφ, fun m e => L (m, e), (fun m e => hL (m, e)), hcoordinate, ?_⟩
  intro m
  have hsum : Tendsto
      (fun N => ∑ e : Fin r, logarithmicAverage {n | c n ≠ e} m (φ N)) atTop
      (𝓝 (∑ e : Fin r, L (m, e))) := by
    have aux : ∀ s : Finset (Fin r), Tendsto
        (fun N => ∑ e ∈ s, logarithmicAverage {n | c n ≠ e} m (φ N)) atTop
        (𝓝 (∑ e ∈ s, L (m, e))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert e s he ih =>
        simpa only [Finset.sum_insert he] using (hcoordinate m e).add ih
    exact aux Finset.univ
  have hconst : Tendsto (fun _N : ℕ => (r : ℝ) - 1) atTop
      (𝓝 (∑ e : Fin r, L (m, e))) := by
    simpa only [logarithmicAverage_complement_sum] using hsum
  exact tendsto_nhds_unique hconst tendsto_const_nhds

/-- Factorials force one fixed color to be large on a multiple of every
positive integer. This is the quantifier step needed before the liminf. -/
theorem exists_color_large_on_multiples {r : ℕ} (hr : 0 < r)
    (L : ℕ+ → Fin r → ℝ)
    (hsum : ∀ m, ∑ e : Fin r, L m e = (r : ℝ) - 1) :
    ∃ e : Fin r, ∀ a : ℕ+, ∃ b : ℕ+,
      1 - 1 / (r : ℝ) ≤ L (a * b) e := by
  classical
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have havg : ∀ m, ∃ e : Fin r, 1 - 1 / (r : ℝ) ≤ L m e := by
    intro m
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty
      (s := Finset.univ) (f := L m) (g := fun _ : Fin r => 1 - 1 / (r : ℝ))
      (show (Finset.univ : Finset (Fin r)).Nonempty from ⟨⟨0, hr⟩, Finset.mem_univ _⟩)
      (fun e _ => h e)
    rw [hsum] at hlt
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
    have heq : (r : ℝ) * (1 - 1 / (r : ℝ)) = (r : ℝ) - 1 := by
      field_simp
    linarith
  let fact : ℕ → ℕ+ := fun n => ⟨(n + 1).factorial, Nat.factorial_pos _⟩
  have hfreq : ∃ᶠ n in Filter.atTop, ∃ e : Fin r,
      1 - 1 / (r : ℝ) ≤ L (fact n) e :=
    Filter.Eventually.frequently (Filter.Eventually.of_forall (fun n => havg (fact n)))
  obtain ⟨e, he⟩ := Filter.frequently_exists.mp hfreq
  refine ⟨e, ?_⟩
  intro a
  obtain ⟨n, hn, hne⟩ := Filter.frequently_atTop.mp he (a : ℕ)
  obtain ⟨b, hb⟩ := Nat.dvd_factorial a.pos (show (a : ℕ) ≤ n + 1 by omega)
  have hbpos : 0 < b := by
    by_contra! hz
    have : b = 0 := by omega
    simp [this] at hb
    exact (Nat.factorial_pos (n + 1)).ne' hb
  let b' : ℕ+ := ⟨b, hbpos⟩
  refine ⟨b', ?_⟩
  have hab : a * b' = fact n := by
    apply Subtype.ext
    exact hb.symm
  simpa only [hab] using hne

/-- Richter's actual density satisfies the complement property from the
introduction. In particular this is not a conditional density wrapper. -/
theorem complementDensityProperty : ComplementDensityProperty density := by
  intro r hr c
  obtain ⟨φ, hφ, L, hL, hconv, hsum⟩ := common_logarithmic_limits c
  obtain ⟨e, he⟩ := exists_color_large_on_multiples (by omega : 0 < r) L hsum
  let p : LogarithmicProfile {n | c n ≠ e} :=
    ⟨φ, hφ, fun m => L m e, fun m => (hL m e).1,
      fun m => (hL m e).2, fun m => hconv m e⟩
  have hlower : ∀ a : ℕ+, 1 - 1 / (r : ℝ) ≤ multiplesSup p a := by
    intro a
    obtain ⟨b, hb⟩ := he a
    exact hb.trans (le_ciSup (f := fun b : ℕ+ => p.value (a * b))
      ⟨1, fun _ ⟨q, hq⟩ => hq ▸ p.le_one (a * q)⟩ b)
  have hprofile : 1 - 1 / (r : ℝ) ≤ profileDensity p :=
    Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop (multiplesSup_le_one p))
      (Filter.Eventually.of_forall hlower)
  exact ⟨e, hprofile.trans (profileDensity_le_density p)⟩

/-- The fixed-positive-Richter-density largeness implication in the
introductory density remark. -/
theorem densityLargeFor_richter_nilBohrRecurrent
    {S : Set ℕ} {δ : ℝ} (hδpos : 0 < δ) (hδone : δ < 1)
    (hS : DensityLargeFor density S δ) : NilBohrRecurrent S :=
  densityLargeFor_nilBohrRecurrent density complementDensityProperty hδpos hδone hS

end NilBohr.RichterDensity

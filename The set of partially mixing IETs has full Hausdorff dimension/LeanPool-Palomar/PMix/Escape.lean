module

public import PMix.Dominance
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Order.Filter.Finite

/-!
# Escape from the exceptional subspaces (§3)

At a reciprocal real place, the last nonzero coefficient of a linear form
in the power coordinates dominates all earlier terms, including the bounded
initial coordinate. If the form ignores every power coordinate, its value
is eventually nonzero by the hypothesis on the initial coordinate alone.
This also covers a tuple consisting solely of that coordinate.
-/

@[expose] public section
noncomputable section

open Filter Finset

namespace PMix.Rounding

variable {K : Type*} [Field K] {β : K} {l C : ℝ} {h : ℕ}
  {y : ℕ → K} {u : ℕ → ℕ} {t : ℕ → Fin h → ℕ}

/-- The coordinate vector for the sparse relation. The powers use the
actual exponents; for an event at index `j` the exponent is `j+1`. -/
def powerTuple (β y : K) (t : Fin h → ℕ) : Fin (h+1) → K :=
  Fin.cons y (fun i ↦ β⁻¹ ^ t i)

/-- No fixed nontrivial scalar relation holds on a cofinal subsequence. -/
theorem escape_relation (σ : K →+* ℝ) (hσ : σ β = l⁻¹) (hl : 1 < l)
    (hy : ∀ᶠ m in atTop, y m ≠ 0)
    (hbound : ∀ᶠ m in atTop, |σ (y m)| ≤ C * l ^ u m)
    (hu : ∀ i, Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {b : K} {a : Fin h → K} (ha : b ≠ 0 ∨ ∃ i, a i ≠ 0) :
    ∀ᶠ m in atTop, b * y m + ∑ i, a i * β⁻¹ ^ t m i ≠ 0 := by
  by_cases htail : ∃ i, a i ≠ 0
  · have ha' : ∃ i, σ (a i) ≠ 0 := by
      obtain ⟨i, hi⟩ := htail
      exact ⟨i, fun he ↦ hi (σ.injective (he.trans (map_zero σ).symm))⟩
    have hx : ∀ᶠ m in atTop, |σ b * σ (y m)| ≤ |σ b| * C * l ^ u m := by
      filter_upwards [hbound] with m hm
      rw [abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hm (abs_nonneg _)
    have hd := dominance_of_gaps (t := fun i m ↦ t m i) (a := fun i ↦ σ (a i))
      hl hx ha' hu ht
    filter_upwards [hd] with m hm he
    apply hm
    simpa only [map_add, map_mul, map_sum, map_pow, map_inv₀, hσ, inv_inv, map_zero]
      using congrArg σ he
  · have hb := ha.resolve_right htail
    have hz : ∀ i, a i = 0 := fun i ↦ not_ne_iff.mp (fun hi ↦ htail ⟨i, hi⟩)
    filter_upwards [hy] with m hm
    simpa only [hz, zero_mul, sum_const_zero, add_zero] using mul_ne_zero hb hm

/-- Escape in terms of a nonzero linear form. -/
theorem escape_dual (σ : K →+* ℝ) (hσ : σ β = l⁻¹) (hl : 1 < l)
    (hy : ∀ᶠ m in atTop, y m ≠ 0)
    (hbound : ∀ᶠ m in atTop, |σ (y m)| ≤ C * l ^ u m)
    (hu : ∀ i, Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {f : (Fin (h+1) → K) →ₗ[K] K} (hf : f ≠ 0) :
    ∀ᶠ m in atTop, f (powerTuple β (y m) (t m)) ≠ 0 := by
  let a (i : Fin (h+1)) := f (fun j ↦ if i = j then 1 else 0)
  have heval (v : Fin (h+1) → K) :
      f v = a 0 * v 0 + ∑ i : Fin h, a i.succ * v i.succ := by
    rw [LinearMap.pi_apply_eq_sum_univ f v, Fin.sum_univ_succ]
    simp only [a, smul_eq_mul, mul_comm]
  have ha : a 0 ≠ 0 ∨ ∃ i : Fin h, a i.succ ≠ 0 := by
    by_contra! hn
    apply hf
    apply LinearMap.ext
    intro v
    rw [heval]
    simp [hn.1, hn.2]
  have hr := escape_relation (a := fun i ↦ a i.succ) σ hσ hl hy hbound hu ht ha
  filter_upwards [hr] with m hm
  rw [heval]
  simpa only [powerTuple, Fin.cons_zero, Fin.cons_succ] using hm

/-- Each proper subspace is eventually avoided, including when `h = 0`. -/
theorem escape_submodule (σ : K →+* ℝ) (hσ : σ β = l⁻¹) (hl : 1 < l)
    (hy : ∀ᶠ m in atTop, y m ≠ 0)
    (hbound : ∀ᶠ m in atTop, |σ (y m)| ≤ C * l ^ u m)
    (hu : ∀ i, Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {S : Submodule K (Fin (h+1) → K)} (hS : S ≠ ⊤) :
    ∀ᶠ m in atTop, powerTuple β (y m) (t m) ∉ S := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hS.lt_top inferInstance
  filter_upwards [escape_dual σ hσ hl hy hbound hu ht hf] with m hm hmem
  apply hm
  rw [← Submodule.mem_bot K, ← hker]
  exact Submodule.mem_map_of_mem hmem

/-- A single eventual bound works simultaneously for all members of any
fixed finite family of exceptional proper subspaces. -/
theorem escape_finite_submodules (σ : K →+* ℝ) (hσ : σ β = l⁻¹) (hl : 1 < l)
    (hy : ∀ᶠ m in atTop, y m ≠ 0)
    (hbound : ∀ᶠ m in atTop, |σ (y m)| ≤ C * l ^ u m)
    (hu : ∀ i, Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (ht : ∀ i j, i < j → Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {F : Set (Submodule K (Fin (h+1) → K))} (hF : F.Finite)
    (hproper : ∀ S ∈ F, S ≠ ⊤) :
    ∀ᶠ m in atTop, ∀ S ∈ F, powerTuple β (y m) (t m) ∉ S :=
  hF.eventually_all.mpr fun S hS ↦ escape_submodule σ hσ hl hy hbound hu ht (hproper S hS)

/-- The same conclusion for a finite union, assuming only the first gap
and each pair of consecutive gaps diverge. No positivity of `h` is required. -/
theorem escape_union_of_successive_gaps (σ : K →+* ℝ) (hσ : σ β = l⁻¹) (hl : 1 < l)
    (hy : ∀ᶠ m in atTop, y m ≠ 0)
    (hbound : ∀ᶠ m in atTop, |σ (y m)| ≤ C * l ^ u m)
    (hfirst : ∀ i : Fin h, i.val = 0 → Tendsto (fun m ↦ t m i - u m) atTop atTop)
    (hsucc : ∀ i j : Fin h, i.val + 1 = j.val →
      Tendsto (fun m ↦ t m j - t m i) atTop atTop)
    {F : Set (Submodule K (Fin (h+1) → K))} (hF : F.Finite)
    (hproper : ∀ S ∈ F, S ≠ ⊤) :
    ∀ᶠ m in atTop, powerTuple β (y m) (t m) ∉ ⋃ S ∈ F, (S : Set (Fin (h+1) → K)) := by
  have hg := successive_gaps (t := fun i m ↦ t m i) hfirst hsucc
  have he := escape_finite_submodules (t := t) σ hσ hl hy hbound (fun i ↦ (hg i).1)
    (fun i j ↦ (hg j).2 i) hF hproper
  filter_upwards [he] with m hm hx
  obtain ⟨S, hS, hmem⟩ := Set.mem_iUnion₂.mp hx
  exact hm S hS hmem

end PMix.Rounding

module

public import IET.LocalGeometry

/-!
# Quantitative cutoff and the shrinking reference intervals
-/

@[expose] public section
noncomputable section

namespace IET.Local

open Filter MeasureTheory Set
open scoped Topology

/-- Using the successor of the floor ensures positivity even for the
initial part of a sequence. The difference is a single level. -/
def cutoff (c a : ℝ) := ⌊c / a⌋₊ + 1

theorem cutoff_pos (c a : ℝ) : 0 < cutoff c a := Nat.succ_pos _

theorem cutoff_bounds {a c : ℝ} (hc : 0 < c) (ha : 0 < a) :
    c ≤ a * cutoff c a ∧ a * cutoff c a ≤ c + a := by
  simp only [cutoff, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
  constructor
  · have h := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one (c / a))
    linarith
  · have h := (le_div_iff₀ ha).mp (Nat.floor_le (div_nonneg hc.le ha.le))
    linarith

theorem cutoff_limit {a : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (ha : ∀ n, 0 < a n)
    (h : Tendsto a atTop (𝓝 0)) :
    Tendsto (fun n => a n * cutoff c (a n)) atTop (𝓝 c) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n => c + a n) atTop (𝓝 c) by simpa using h.const_add c)
    (fun n => (cutoff_bounds hc (ha n)).1) (fun n => (cutoff_bounds hc (ha n)).2)

/-- Given positive limiting rescaled heights we can choose one positive
constant so that the first cutoff levels fit in every letter. -/
theorem choose_cutoff {ι : Type*} [Fintype ι] [Nonempty ι]
    {a : ℕ → ℝ} {k : ℕ → ι → ℤ} {r : ι → ℝ}
    (ha : ∀ n, 0 < a n) (h : Tendsto a atTop (𝓝 0))
    (hr : ∀ i, 0 < r i)
    (hk : ∀ i, Tendsto (fun n => a n * k n i) atTop (𝓝 (r i))) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => a n * cutoff c (a n)) atTop (𝓝 c) ∧
      ∀ᶠ n in atTop, ∀ i, (cutoff c (a n) : ℤ) < k n i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  let c := r i / 2
  have hc := half_pos (hr i)
  have hl := cutoff_limit hc ha h
  refine ⟨c, hc, hl, eventually_all.mpr fun j => ?_⟩
  have hlt : c < r j := (half_lt_self (hr i)).trans_le (hi j (Finset.mem_univ _))
  filter_upwards [hl.eventually_lt (hk j) hlt] with n hn
  have he : (cutoff c (a n) : ℝ) < k n j := lt_of_mul_lt_mul_left hn (ha n).le
  exact_mod_cast he

variable {μ ω : Measure ℝ} {T : ℝ → ℝ} {u : ℕ → Tower μ ω}

/-- A witness can be supplied by giving the left endpoints of intervals
of length at most one original base width covering the reference levels.
No external test or limiting functional is required. -/
def interval_witness {D : Set ℝ} (r : ∀ n, Reference (u n))
    {c : ℝ} (hc : 0 < c) (hm : 0 < ω.real D)
    (hd : ∀ᵐ y ∂ω, ∀ᶠ n in atTop, y ∈ (r n).base ↔ y ∈ D)
    (ht : ∀ n, (u n).Advances T)
    (ha : Tendsto (fun n => (u n).a) atTop (𝓝 0))
    (hq : ∀ n, (u n).q = cutoff c (u n).a)
    (z : ∀ n, Fin (u n).q → ℝ)
    (hlevel : ∀ n l, (r n).part l ⊆ Icc (z n l) (z n l + (u n).a)) :
    Witness T u D where
  ref := r
  z := z
  c := c
  pos := hc
  mass := hm
  cuts := hd
  advance := ht
  height n := by rw [hq n]; exact cutoff_pos _ _
  shrink := ha
  size := by
    simp_rw [hq]
    exact cutoff_limit hc (fun n => (u n).pos) ha
  close δ hδ := by
    filter_upwards [ha.eventually (gt_mem_nhds hδ)] with n hn
    intro l x hx
    obtain ⟨h₁,h₂⟩ := hlevel n l hx
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h₁)]
    linarith

end IET.Local

end

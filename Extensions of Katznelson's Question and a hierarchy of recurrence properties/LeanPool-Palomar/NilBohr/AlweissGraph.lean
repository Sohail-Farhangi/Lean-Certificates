module

public import NilBohr.AlweissCompact
public import NilBohr.QuantitativeBohrPigeonhole
public import Mathlib.Combinatorics.Pigeonhole

/-!
# From a finite-dimensional orbit closure to the phase configuration

The orbit condition has no distinguished coordinate or phase pattern.
It asks for arbitrarily many free coordinates, whose variation is accompanied
by linear changes in boundedly many other coordinates. The dimension bound
must precede the number of free coordinates. The proof below uses a box
partition on the dependent coordinates only.
-/

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset QuantitativeBohr

/-- The number of boxes along each dependent circle. -/
def bins (C : ℕ) : ℕ := 1000000000000 * (C + 1)

theorem bins_pos (C : ℕ) : 0 < bins C := by unfold bins; positivity

/-- One block of free indices, together with at most `C` dependent indices.
The column `A i` describes the response to changing coordinate `i`.
Coordinates outside the listed dependent indices do not change. -/
structure Graph (C : ℕ) where
  free : Finset ℕ
  dep : Fin C → ℕ
  A : ℕ → ℕ → ℝ
  zero : ∀ i j, j ∉ univ.image dep → A i j = 0

/-- Coordinates on the graph, including the change at dependent indices. -/
def Graph.point {C : ℕ} (G : Graph C) (x : ℕ → ℝ) (j : ℕ) :=
  x j + ∑ i ∈ G.free, x i * G.A i j

/-- A finite-dimensional joint density input. The bound `C` can depend on
the previous prefix and the test complexity. It cannot grow with the number
of requested free coordinates. The matrix and the list of dependent
coordinates may depend on the real test coefficients. -/
def GraphInput : Prop :=
  ∀ (s : Prefix) (k : ℕ), ∃ C : ℕ, ∀ L : ℕ, ∃ t : Prefix, s.Extends t ∧
    ∀ m : ℕ, 0 < m → m ≤ k → ∀ P : Fin m → SpecialGP, (∀ i, complexity (P i) ≤ k) →
      ∃ G : Graph C, G.free ⊆ range t.len ∧ L ≤ G.free.card ∧
      ∀ x : ℕ → ℝ, (∀ j, j ∉ G.free → x j = 0) → ∀ ε : ℝ, 0 < ε →
        ∃ d : ℕ, 0 < d ∧
          (∀ i, Safe (P i) d ∧ integerDistance ((P i).eval d) < ε) ∧
          ∃ z : ℕ → ℤ, ∀ j, j < t.len →
            |(d : ℝ) * t.freq j - z j - G.point x j| ≤ ε

/-- A bin contains an index and 20,000 further indices. -/
theorem same_box {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∀ a ∈ J, ∀ j ∈ univ.image G.dep,
        |Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)| ≤
          1 / (bins C : ℝ) := by
  let b (a : ℕ) (j : Fin C) :=
    fractionalBin (bins C) (bins_pos C) (G.A a (G.dep j) / 2000000)
  have hc : (univ : Finset (Fin C → Fin (bins C))).card * 20000 < G.free.card := by
    simpa using hn
  obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := G.free) (f := b) (fun a _ => mem_univ (b a)) hc
  let T := G.free.filter (fun a => b a = y)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (show 0 < T.card from lt_trans (by decide) hy)
  have he : 20000 ≤ (T.erase i).card := by
    rw [card_erase_of_mem hi]
    change 20000 < T.card at hy
    omega
  obtain ⟨J, hJ, hj⟩ := exists_subset_card_eq he
  have hm (a : ℕ) (ha : a ∈ J) := mem_filter.mp (mem_erase.mp (hJ ha)).2
  refine ⟨i, (mem_filter.mp hi).1, J, fun a ha => (hm a ha).1,
    fun h => (mem_erase.mp (hJ h)).1 rfl, hj, ?_⟩
  intro a ha j hdep
  obtain ⟨u, _, rfl⟩ := mem_image.mp hdep
  exact (same_fractionalBin_close _ (bins_pos C) _ _
    (congrFun ((hm a ha).2.trans (mem_filter.mp hi).2.symm) u)).le

/-- A signed sum of elementary displacements. -/
def spike (i : ℕ) (J : Finset ℕ) (j : ℕ) : ℝ :=
  (if j ∈ J then 1 / 2000000 else 0) - (if j = i then 1 / 100 else 0)

theorem spike_sum (i : ℕ) (J : Finset ℕ) (hJ : J.card = 20000) (N : ℕ) :
    ∑ j ∈ range N, |spike i J j| ≤ 1 / 50 := by
  have hle (j : ℕ) : |spike i J j| ≤
      (if j ∈ J then (1 / 2000000 : ℝ) else 0) +
      (if j = i then (1 / 100 : ℝ) else 0) := by
    unfold spike
    split_ifs <;> norm_num
  refine (sum_le_sum fun j _ => hle j).trans ?_
  rw [sum_add_distrib, sum_ite_mem, sum_ite_eq', sum_const, nsmul_eq_mul]
  have hc : ((range N ∩ J).card : ℝ) ≤ 20000 := by
    exact_mod_cast (Finset.card_le_card inter_subset_right).trans_eq hJ
  split <;> linarith

theorem spike_image {C : ℕ} (G : Graph C) {i : ℕ} (hi : i ∈ G.free)
    {J : Finset ℕ} (hJ : J ⊆ G.free) (hj : J.card = 20000) (j : ℕ) :
    G.point (spike i J) j = spike i J j +
      ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) := by
  have hid (a : ℕ) : spike i J a * G.A a j =
      (if a ∈ J then G.A a j / 2000000 else 0) -
      (if a = i then G.A a j / 100 else 0) := by
    unfold spike
    split_ifs <;> ring
  unfold Graph.point
  simp_rw [hid]
  rw [sum_sub_distrib, sum_ite_mem, Finset.inter_eq_right.mpr hJ,
    sum_ite_eq', ite_eq_left hi, sum_sub_distrib, sum_const, hj, nsmul_eq_mul]
  push_cast
  ring

theorem graph_spike {C : ℕ} (G : Graph C)
    (hn : bins C ^ C * 20000 < G.free.card) :
    ∃ i ∈ G.free, ∃ J : Finset ℕ, J ⊆ G.free ∧ i ∉ J ∧ J.card = 20000 ∧
      ∃ u : ℕ → ℤ, ∀ j, |G.point (spike i J) j - u j - spike i J j| ≤
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
  obtain ⟨i, hi, J, hJ, hni, hj, hc⟩ := same_box G hn
  let u (j : ℕ) := ∑ a ∈ J, (⌊G.A a j / 2000000⌋ - ⌊G.A i j / 2000000⌋)
  refine ⟨i, hi, J, hJ, hni, hj, u, ?_⟩
  intro j
  rw [spike_image G hi hJ hj]
  by_cases hd : j ∈ univ.image G.dep
  · rw [ite_eq_left hd]
    have he : spike i J j + ∑ a ∈ J, (G.A a j / 2000000 - G.A i j / 2000000) -
        (u j : ℝ) - spike i J j =
        ∑ a ∈ J, (Int.fract (G.A a j / 2000000) - Int.fract (G.A i j / 2000000)) := by
      unfold u
      push_cast
      simp only [Int.fract, sum_sub_distrib]
      ring
    rw [he]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun a ha => hc a ha j hd).trans ?_)
    rw [sum_const, hj, nsmul_eq_mul]
    push_cast
    exact le_of_eq (by ring)
  · have hz (a : ℕ) := G.zero a j hd
    simp [u, hz, hd]

theorem graph_error_bound (C : ℕ) :
    ((C : ℝ) + 1) * (20000 / (bins C : ℝ)) ≤ 1 / 10000000 := by
  have hp : (0 : ℝ) < bins C := Nat.cast_pos.mpr (bins_pos C)
  rw [← mul_div_assoc, div_le_iff₀ hp]
  unfold bins
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) C]

theorem graph_error_sum (C N : ℕ) (dep : Fin C → ℕ) :
    ∑ j ∈ range N, (if j ∈ univ.image dep then (20000 : ℝ) / bins C else 0)
      ≤ 1 / 10000000 := by
  have hc : (range N ∩ univ.image dep).card ≤ C :=
    (card_le_card inter_subset_right).trans (card_image_le.trans (by simp))
  rw [sum_ite_mem, sum_const, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ?_ (by positivity)).trans (graph_error_bound C)
  exact (Nat.cast_le.mpr hc).trans (by linarith)

theorem graph_error (C : ℕ) : (20000 : ℝ) / bins C ≤ 1 / 10000000 := by
  apply le_trans _ (graph_error_bound C)
  exact le_mul_of_one_le_left (by positivity) (by simp)

theorem fromGraph (h : GraphInput) : PointwiseInput := by
  intro s k
  obtain ⟨C, hC⟩ := h s k
  obtain ⟨t, he, ht⟩ := hC (bins C ^ C * 20000 + 1)
  refine ⟨t, he, ?_⟩
  intro m hm hmk P hp
  obtain ⟨G, hsub, hcard, horbit⟩ := ht m hm hmk P hp
  obtain ⟨i, hi, J, hJ, hni, hj, u, hu⟩ := graph_spike G hcard
  have hs (j : ℕ) (hj' : j ∉ G.free) : spike i J j = 0 := by
    have hj₁ : j ∉ J := fun hmem => hj' (hJ hmem)
    have hj₂ : j ≠ i := fun heq => hj' (heq.symm ▸ hi)
    simp [spike, hj₁, hj₂]
  let ε := min (1 / ((k : ℝ) + 1)) (1 / (10000000 * ((t.len : ℝ) + 1)))
  have hε : 0 < ε := by unfold ε; positivity
  have heps : ((t.len : ℝ) + 1) * ε ≤ 1 / 10000000 := by
    have hh : ε ≤ 1 / (10000000 * ((t.len : ℝ) + 1)) := min_le_right _ _
    have ht' := (le_div_iff₀ (by positivity)).mp hh
    linarith
  have heps' : ε ≤ 1 / 10000000 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) t.len]
  obtain ⟨d, hd, htest, z, hphase⟩ := horbit (spike i J) hs ε hε
  let w (j : ℕ) := (d : ℝ) * t.freq j - ((z j + u j : ℤ) : ℝ)
  have herr (j : ℕ) (hjt : j < t.len) :
      |w j - spike i J j| ≤ ε +
        if j ∈ univ.image G.dep then (20000 : ℝ) / bins C else 0 := by
    rw [show w j - spike i J j =
        ((d : ℝ) * t.freq j - z j - G.point (spike i J) j) +
        (G.point (spike i J) j - u j - spike i J j) by unfold w; push_cast; ring]
    exact (abs_add_le _ _).trans (add_le_add (hphase j hjt) (hu j))
  have hclose (j : ℕ) (hjt : j < t.len) : |w j - spike i J j| ≤ 1 / 5000000 := by
    refine (herr j hjt).trans ?_
    split <;> linarith [graph_error C]
  have hit : i < t.len := mem_range.mp (hsub hi)
  refine ⟨d, ⟨hd, le_rfl, i, fun j => z j + u j, w, hit, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j _
    exact (sub_add_cancel _ _).symm
  · have hh := hclose i hit
    simp [spike, hni] at hh
    linarith
  · intro j hjt hji
    have hsmall : |spike i J j| ≤ 1 / 2000000 := by
      unfold spike
      rw [ite_eq_right hji]
      split <;> norm_num
    have ht' : |w j| ≤ |w j - spike i J j| + |spike i J j| := by
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    linarith [hclose j hjt]
  · have hsum : ∑ j ∈ range t.len, |w j - spike i J j| ≤ 1 / 5000000 := by
      refine (sum_le_sum fun j hj' => herr j (mem_range.mp hj')).trans ?_
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      linarith [graph_error_sum C t.len G.dep]
    refine le_trans (b := ∑ j ∈ range t.len, (|w j - spike i J j| + |spike i J j|)) ?_ ?_
    · apply sum_le_sum
      intro j _
      simpa using abs_add_le (w j - spike i J j) (spike i J j)
    · rw [sum_add_distrib]
      linarith [spike_sum i J hj t.len]
  · intro a
    exact ⟨(htest a).1, (htest a).2.trans_le (min_le_left _ _)⟩

/-- The finite-dimensional graph estimate is sufficient for the seed.
The graph estimate is proved from the circle tower in `AlweissTowers`. -/
theorem seed_of_graph (h : GraphInput) :
    ∃ E : Set ℕ, NilBohrRecurrent E ∧ ¬ TwoLarge E :=
  seed (fromPrefix (fromPointwise (fromGraph h)))

end NilBohr.Alweiss

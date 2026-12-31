module

public import PMix.Survivors
public import PMix.Cylinder

/-! # The abstract dimension estimate for surviving parameters
The coding need be faithful only on survivors. There are no implicit
regularity assumptions about the image of their parameter set. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter Metric
open scoped ENNReal

namespace PMix.Tree.Avoidance

variable {A X : Type*} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
  [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

structure Windows (D : Avoidance A) (E : ℝ) : Prop where
  split : ∀ w, (∑ a : A, D.W (w ++ [a])) = D.W w
  inflation : 0 ≤ E
  tails : ∃ p : ℕ → ℝ,
    (∀ N, ∑ l ∈ Finset.range (N+1), E^(l+1) * p l ≤ E - 1) ∧
      ∀ w : List A, ∀ l, D.future w.length w (l+1) ≤ p l * D.W w

/-- The unnormalized coding weights may depend on the whole prefix.
The bound on them includes the inflation already paid for deleting bad words. -/
structure Coding (D : Avoidance A) (E d : ℝ) (X : Type*) [MetricSpace X]
    [MeasurableSpace X] where
  code : (ℕ → A) → X
  meas : Measurable code
  V : Measure X
  U : List A → Set X
  C : ℝ
  r₀ : ℝ
  M : ℝ
  a : ℝ
  b : ℝ
  K : ℝ
  hC : 0 < C
  hr₀ : 0 < r₀
  hM : 0 < M
  ha : 0 < a
  hb : 0 ≤ b
  hK : 0 < K
  hvol : ∀ x : X, ∀ r : ℝ, 0 < r → r < r₀ →
    V (ball x r) ≤ ENNReal.ofReal (C * r ^ d)
  hm : ∀ w : List A, 0 < w.length → MeasurableSet (U w)
  hd : ∀ v w : List A, 0 < v.length → v.length = w.length → v ≠ w → AEDisjoint V (U v) (U w)
  hdiam : ∀ w : List A, 0 < w.length → ediam (U w) ≤ ENNReal.ofReal (M * Real.exp (-a * w.length))
  faithful : ∀ ω ∈ D.survivors, ∀ w : List A, 0 < w.length → (code ω ∈ U w ↔ ω ∈ cyl w)
  hcost : ∀ w : List A, 0 < w.length → ENNReal.ofReal (E^w.length * D.W w) ≤
    ENNReal.ofReal (K * Real.exp (b * w.length)) * V (U w)

theorem dimH_surviving {D : Avoidance A} {E d : ℝ} (hw : D.Windows E)
    (G : D.Coding E d X) :
    ENNReal.ofReal (d - G.b / G.a) ≤ dimH (G.code '' D.survivors) := by
  obtain ⟨p, hp, hcond⟩ := hw.tails
  obtain ⟨ν, hin, hs, hm⟩ := D.exists_surviving_law hw.split hw.inflation p hp hcond
  have hpos : 0 < ν.map G.code (G.code '' D.survivors) := by
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply_image G.meas.aemeasurable _)
    have hsub : univ ≤ᵐ[ν] D.survivors := hs.mono fun _ hw _ ↦ hw
    exact (show 0 < ν univ by simp).trans_le (measure_mono_ae hsub)
  let U (n : ℕ) (i : {w : List A // w.length = n}) := G.U i.1
  have hmeas (n : ℕ) (hn : 0 < n) (i : {w : List A // w.length = n}) :
      MeasurableSet (U n i) := G.hm i.1 (i.2.symm ▸ hn)
  refine dimH_of_cylinder_bound U hpos G.hC G.hr₀ G.hM G.ha G.hb G.hK G.hvol hmeas ?_ ?_ ?_ ?_
  · intro n hn i j hij
    exact G.hd _ _ (i.2.symm ▸ hn) (i.2.trans j.2.symm) (fun h ↦ hij (Subtype.ext h))
  · intro n hn i
    simpa only [i.2] using G.hdiam i.1 (i.2.symm ▸ hn)
  · intro n hn
    apply (ae_map_iff (p := fun y ↦ y ∈ ⋃ i, U n i) G.meas.aemeasurable (MeasurableSet.iUnion (hmeas n hn))).mpr
    filter_upwards [hs] with ω hω
    refine mem_iUnion.mpr ⟨⟨word ω n, length_word ω n⟩, ?_⟩
    exact (G.faithful ω hω (word ω n) (by simpa only [length_word] using hn)).mpr (by simp [cyl])
  · intro n hn i
    have hi : 0 < i.val.length := i.2.symm ▸ hn
    rw [Measure.map_apply G.meas (hmeas n hn i)]
    have hh : G.code ⁻¹' U n i ≤ᵐ[ν] cyl i.val := by
      filter_upwards [hs] with ω hω
      exact (G.faithful ω hω i.val hi).mp
    refine (measure_mono_ae hh).trans ((hm i.val).trans ?_)
    simpa only [i.2] using G.hcost i.val hi

end PMix.Tree.Avoidance

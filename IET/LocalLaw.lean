module

public import IET.LocalCompose
public import IET.LocalState
public import IET.ClockWords

/-!
# Exact unscaled clock transport along an induction

The approximation index may change. The integer clock does not acquire
the factor of the base length; only the limiting real roof does.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory IET.Compress IET.Boundary IET.Hierarchy IET.Prefix Mixing
open scoped InnerProductSpace Topology ComplexConjugate

variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Layout ι} {P : Layout κ} {Q : Layout ι} {C : Base} {r : ι → ℝ}

theorem strict_diagonal {F : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, F j n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∀ j, F j (s j) := by
  choose N hN using fun j => eventually_atTop.mp (h j)
  let s : ℕ → ℕ := Nat.rec (N 0) fun j p => max (p+1) (N (j+1))
  have hmono : StrictMono s := strictMono_nat_of_lt_succ fun j =>
    lt_of_lt_of_le (Nat.lt_succ_self (s j)) (le_max_left _ _)
  refine ⟨s, hmono, fun j => hN j (s j) ?_⟩
  cases j with
  | zero => exact le_rfl
  | succ j => exact le_max_right _ _

namespace Induction

variable {ε : ℕ → ℝ} (I : Induction L P C)

/-- For every desired accuracy, all sufficiently late original
approximations can be reinduced with exactly the substituted heights. -/
theorem eventual_approx (V : ∀ n, Approx T L r (ε n)) (he : Tendsto ε atTop (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n in atTop, ∃ A : Approx T P (I.roof r) t,
      A.h = fun j => cost (V n).h (I.word j) := by
  have hs : Tendsto (fun n => (V n).B.a) atTop (𝓝 0) :=
    squeeze_zero (fun n => (V n).B.pos.le) (fun n => (V n).small) he
  have hm : Tendsto (fun n => ((V n).B.sub C).a) atTop (𝓝 0) := by
    simpa [Base.sub] using hs.mul_const C.a
  have hh (j : κ) := (I.returns V he j ht).and
    ((Metric.tendsto_nhds.mp (I.times V he j) t ht).and
    (Metric.tendsto_nhds.mp (I.shifts V he j) t ht))
  filter_upwards [hm.eventually (gt_mem_nhds ht), eventually_all.mpr hh] with n hn hj
  refine ⟨⟨(V n).B.sub C, fun j => cost (V n).h (I.word j),
    fun j => cost (V n).d (I.word j) / C.a, hn.le, ?_, ?_, fun j => (hj j).1⟩,rfl⟩
  · intro j
    have hx := (hj j).2.1
    rw [Real.dist_eq] at hx
    exact hx.le
  intro j
  have hx := (hj j).2.2
  rw [Real.dist_eq] at hx
  exact hx.le

theorem reapproximate (V : ∀ n, Approx T L r (ε n)) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, 0 < ε n) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ W : ∀ n, Approx T P (I.roof r) (ε n),
      ∀ n, (W n).h = fun j => cost (V (s n)).h (I.word j) := by
  obtain ⟨s,hs,hw⟩ := strict_diagonal (fun j => I.eventual_approx V he (hp j))
  choose W hW using hw
  exact ⟨s,hs,W,hW⟩

variable [DecidableEq ι] (J : Induction L Q C)
  (D : (ι → ℤ) ≃+ (ι → ℤ))
  (hD : ∀ i, D (Clock.letter i) = gain Clock.letter (J.word i))

include hD in
theorem clock_eq {e t : ℝ} (V : Approx T L r e) (W : Approx T Q (J.roof r) t)
    (hw : W.h = fun j => cost V.h (J.word j)) :
    W.clock = V.clock.comp D.toAddMonoidHom := by
  have he (w : List ι) : ((cost V.h w : ℕ) : ℤ) = gain (fun i => (V.h i : ℤ)) w := by
    simp [gain, cost, List.map_map]
    rfl
  unfold Approx.clock
  rw [hw]
  simp_rw [he]
  exact AddMonoidHom.ext (Clock.integers_word J.word D hD _)

include hD in
theorem scaled (r : ι → ℝ) (a : ι → ℤ) :
    Clock.roof r (D a) = C.a⁻¹ * Clock.roof (J.roof r) a := by
  apply Clock.roof_word J.word D hD r (J.roof r) C.a⁻¹ _ a
  intro i
  rw [roof, inv_mul_cancel_left₀ C.pos.ne']
  rfl

include hD in
theorem rebase (V : ∀ n, Approx T L r (ε n)) (he : Tendsto ε atTop (𝓝 0))
    (hp : ∀ n, 0 < ε n) (hd : Clock.Dichotomy (fun n => (V n).clock)) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ W : ∀ n, Approx T Q (J.roof r) (ε n),
      (∀ n, (W n).clock = (V (s n)).clock.comp D.toAddMonoidHom) ∧
      Clock.Dichotomy (fun n => (W n).clock) ∧
      Clock.Arrow (fun n => (V n).clock) (fun n => (W n).clock) D
        (Clock.roof r) (Clock.roof (J.roof r)) C.a⁻¹ := by
  obtain ⟨s,hs,W,hw⟩ := J.reapproximate V he hp
  have ht (n : ℕ) := J.clock_eq D hD (V (s n)) (W n) (hw n)
  refine ⟨s,hs,W,ht,?_⟩
  rw [show (fun n => (W n).clock) = _ from funext ht]
  obtain ⟨hd',hr⟩ := hd.rebase D hs
  exact ⟨hd',hr,inv_pos.mpr C.pos,J.scaled D hD r⟩

end Induction

variable [DecidableEq ι] {σ : Measure Frequency} {ν : Measure (Phase (ι → ℤ))}

/-- Every law arising at the old chart supplies a law at the new chart:
it is the pushforward by the dual of the (unscaled) integral gain map. -/
theorem HasLaw.transport (hm : HasLaw T L r σ ν)
    (J : Induction L Q C) (D : (ι → ℤ) ≃+ (ι → ℤ))
    (hD : ∀ i, D (Clock.letter i) = gain Clock.letter (J.word i)) :
    HasLaw T Q (J.roof r) σ (ν.map (Clock.pull D.toAddMonoidHom)) := by
  obtain ⟨e,V,hp,he,hM⟩ := hm
  obtain ⟨s,hs,W,hw⟩ := J.reapproximate V he hp
  refine ⟨e,W,hp,he,?_⟩
  intro a
  rw [integral_map (Clock.pull_measurable _).aemeasurable
    (wave _).continuous.aestronglyMeasurable]
  refine ((hM (D a)).comp hs.tendsto_atTop).congr' ?_
  apply Eventually.of_forall
  intro n
  dsimp only [Function.comp_apply]
  rw [J.clock_eq D hD (V (s n)) (W n) (hw n)]
  rfl

end IET.Chart

end

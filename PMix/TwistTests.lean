module

public import PMix.PhaseVoice
public import PMix.SlidePair
public import PMix.GaugeReturn

/-! # Testing the phase difference at countably many times -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Pair}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

open PMix.Components


theorem good_of_rat [IsFiniteMeasure ν] (hz : Tuned z) {d : ℝ}
    (h : ∀ q : ℚ, diff ν (C.voice z q) ≤ d) : Good ν (C.voice z) d := by
  intro t
  obtain ⟨q,hq,ht⟩ := rats_above t
  have hu : Tendsto (fun j ↦ (q j : ℝ)) atTop (𝓝[≥] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht,.of_forall fun j ↦ (hq j).le⟩
  let f (t : ℝ) (p : C.Pair) := ‖C.voice z t p.1 - C.voice z t p.2‖
  have hm r : Measurable (f r) :=
    (((C.mvoice z r).comp measurable_fst).sub ((C.mvoice z r).comp measurable_snd)).norm
  have hb r (p : C.Pair) : ‖f r p‖ ≤ 2 := by
    unfold f voice
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (by rw [hz.unit,hz.unit]; norm_num)
  have he (p : C.Pair) : Tendsto (fun j ↦ f (q j) p) atTop (𝓝 (f t p)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hu.eventually (C.voice_near t p.1),hu.eventually (C.voice_near t p.2)]
      with j hj hk
    simp only [f,voice,hj,hk]
  have hl := tendsto_integral_of_dominated_convergence (μ:=ν)
    (F:=fun j ↦ f (q j)) (f:=f t) (fun _ ↦ (2:ℝ))
    (fun _ ↦ (hm _).aestronglyMeasurable) (integrable_const _)
    (fun _ ↦ .of_forall (hb _)) (.of_forall he)
  exact le_of_tendsto hl (.of_forall fun j ↦ h (q j))

end PMix.Sectors.Board.Rows

module

public import Szemeredi.MomentsRect
public import Szemeredi.GraphFaces

@[expose] public section
noncomputable section
open MeasureTheory Filter Szemeredi.Backward
open scoped Topology RealInnerProductSpace
namespace Szemeredi.Moments

variable {Ω X : Type*} {Y L K : MeasurableSpace Ω} {m C : MeasurableSpace X}
  [mo : MeasurableSpace Ω] [mx : MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {x : Ω → X}


/-! ## From graph compatibility to parent-field stability -/

open Set
open Szemeredi.Graph (Cell box)

variable {S : Type*} {R : S → X → X} (hR : ∀ s, MeasurePreserving (R s) ν ν)
  (q : Ultrafilter S) (hm : m ≤ mx)

def leak (s : S) : H ν →L[ℝ] H ν :=
  (U (hR s)).toContinuousLinearMap - (Q hm).comp (U (hR s)).toContinuousLinearMap

theorem leak_def (s : S) (a : H ν) :
    leak hR hm s a = U (hR s) a - Q hm (U (hR s) a) := rfl

theorem leak_near (s : S) (a b : H ν) (hb : AEStronglyMeasurable[m] b ν) :
    ‖leak hR hm s a‖ ≤ 2 * ‖U (hR s) a - b‖ := by
  rw [leak_def, two_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ b _).trans (add_le_add le_rfl ?_)
  rw [norm_sub_rev]
  exact (show ‖Q hm (U (hR s) a) - b‖ ≤ ‖U (hR s) a - b‖ from by
    have h := Q_norm hm (U (hR s) a - b)
    rwa [map_sub, Q_fix _ hb] at h)

theorem leak_norm (s : S) (a : H ν) : ‖leak hR hm s a‖ ≤ 2 * ‖a‖ := by
  simpa only [sub_zero, (U (hR s)).norm_map] using
    leak_near hR hm s a 0 (aestronglyMeasurable_zero.congr (Lp.coeFn_zero ℝ 2 ν).symm)

theorem leak_closed :
    IsClosed {a : H ν | Tendsto (fun s => leak hR hm s a) q (𝓝 0)} := by
  apply isClosed_of_closure_subset
  intro a ha
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b, hb, h⟩ := Metric.mem_closure_iff.mp ha (ε / 4) (by positivity)
  rw [dist_eq_norm] at h
  change Tendsto (fun s => leak hR hm s b) q (𝓝 0) at hb
  filter_upwards [Metric.tendsto_nhds.mp hb _ (half_pos hε)] with s hs
  have h₁ := leak_norm hR hm s (a - b)
  rw [map_sub] at h₁
  refine (dist_triangle _ (leak hR hm s b) _).trans_lt ?_
  rw [dist_eq_norm]
  linarith

variable [IsProbabilityMeasure ν]

theorem indicator_gap {A B : Set X} (ha : MeasurableSet A) (hb : MeasurableSet B) :
    ‖ind ν ha 1 - ind ν hb 1‖ ^ 2 = ν.real {x | ¬ (x ∈ A ↔ x ∈ B)} := by
  have he : MeasurableSet {x | ¬ (x ∈ A ↔ x ∈ B)} := (ha.iff hb).compl
  rw [norm_sq_integral, ← integral_indicator_one he]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (ind ν ha 1) (ind ν hb 1), ind_ae (μ := ν) ha 1,
    ind_ae (μ := ν) hb 1] with x h₁ h₂ h₃
  rw [h₁, Pi.sub_apply, h₂, h₃]
  by_cases h : x ∈ A <;> by_cases k : x ∈ B <;> simp [h, k]

variable {I Z : Type*} [Fintype I] [mz : MeasurableSpace Z]
  {F : X → Cell I Z} {V : S → X → Cell I Z}

/-- Compatibility on each single strict parent, tested on events. -/
def Compatible (ν : Measure X) (q : Ultrafilter S) (R : S → X → X)
    (F : X → Cell I Z) (V : S → X → Cell I Z) : Prop :=
  ∀ i : I, ∀ A : Set Z, MeasurableSet A →
    Tendsto (fun s => ν.real {x | ¬ (F (R s x) i ∈ A ↔ V s x i ∈ A)}) q (𝓝 0)

theorem compatible_box (hc : Compatible ν q R F V) (A : I → Set Z)
    (ha : ∀ i, MeasurableSet (A i)) :
    Tendsto (fun s => ν.real {x | ¬ (F (R s x) ∈ box A ↔ V s x ∈ box A)}) q (𝓝 0) := by
  have h := tendsto_finsetSum (f := fun i s =>
      ν.real {x | ¬ (F (R s x) i ∈ A i ↔ V s x i ∈ A i)})
    (a := fun _ => (0 : ℝ)) Finset.univ (fun i _ => hc i _ (ha i))
  rw [Finset.sum_const_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun s => ?_) h
  refine le_trans (measureReal_mono ?_) (measureReal_iUnion_fintype_le _)
  intro x hx
  by_contra h'
  exact hx (forall_congr' fun i => not_not.mp fun hi => h' (Set.mem_iUnion.mpr ⟨i, hi⟩))

theorem stable_of_compatible (hF : Measurable F)
    (hV : ∀ s, Measurable[MeasurableSpace.comap F inferInstance] (V s))
    (hc : Compatible ν q R F V) :
    Stable hR q hF.comap_le := by
  intro a B ha _
  let law : ProbabilityMeasure (Cell I Z) := ⟨ν.map F, inferInstance⟩
  have hp : MeasurePreserving F ν (law : Measure _) := ⟨hF, rfl⟩
  obtain ⟨u, rfl⟩ := pull_exists hp ha
  apply tendsto_zero_iff_norm_tendsto_zero.mp
  let T := leak hR hF.comap_le
  refine Szemeredi.Graph.boxes_gen.induct law
    (P := fun f => Tendsto (fun s => T s (pull hp f)) q (𝓝 0)) ?_ ?_ ?_ ?_ u
  · rintro _ ⟨A, hA, rfl⟩
    have hb : MeasurableSet (box A) := Szemeredi.Graph.boxes_gen.meas ⟨A, hA, rfl⟩
    let g (s : S) := ind ν (hF.comap_le _ ((hV s) hb)) 1
    let e := pull hp (ind (law : Measure _) hb 1)
    have hnorm (s : S) : ‖U (hR s) e - g s‖ ^ 2 =
        ν.real {x | ¬ (F (R s x) ∈ box A ↔ V s x ∈ box A)} := by
      change ‖pull (hR s) (pull hp (ind (law : Measure _) hb 1)) - g s‖ ^ 2 = _
      rw [pull_ind, pull_ind]
      exact indicator_gap _ _
    have hgap : Tendsto (fun s => ‖U (hR s) e - g s‖ ^ 2) q (𝓝 0) := by
      simp_rw [hnorm]
      exact compatible_box q hc _ hA
    have hsmall : Tendsto (fun s => ‖U (hR s) e - g s‖) q (𝓝 0) := by
      simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hgap.sqrt
    have hh := hsmall.const_mul 2
    rw [mul_zero] at hh
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun s =>
      leak_near hR hF.comap_le s e (g s)
        (ind_base (hF.comap_le _ ((hV s) hb)) ((hV s) hb) 1)) hh
  · intro f g hf hg
    simpa only [map_add, zero_add] using hf.add hg
  · intro c f hf
    simpa only [map_smul, smul_zero] using hf.const_smul c
  · exact (leak_closed hR q hF.comap_le).preimage (pull hp).continuous

end Szemeredi.Moments

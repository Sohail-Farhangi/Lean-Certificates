module

public import Szemeredi.WAPDual
public import Mathlib.Analysis.LocallyConvex.WeakDual

/-! # The weak compactness definition and the iterated-limit criterion -/
@[expose] public section
noncomputable section
open Set Filter MeasureTheory TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable

variable {S : Type*} [TopologicalSpace S]

section
variable {𝕜 : Type*} [RCLike 𝕜]

abbrev weak (f : S →ᵇ 𝕜) := toWeakSpace 𝕜 (S →ᵇ 𝕜) f
abbrev unweak (w : WeakSpace 𝕜 (S →ᵇ 𝕜)) := (toWeakSpace 𝕜 (S →ᵇ 𝕜)).symm w

theorem weak_eval (L : (S →ᵇ 𝕜) →L[𝕜] 𝕜) :
    Continuous (fun w : WeakSpace 𝕜 (S →ᵇ 𝕜) => L (unweak w)) :=
  WeakBilin.eval_continuous (topDualPairing 𝕜 (S →ᵇ 𝕜)).flip L

theorem weak_t2 : T2Space (WeakSpace 𝕜 (S →ᵇ 𝕜)) := by
  constructor
  intro x y h
  obtain ⟨s,hs⟩ : ∃ s, unweak x s ≠ unweak y s := by
    by_contra! he
    exact h ((toWeakSpace 𝕜 _).symm.injective (BoundedContinuousFunction.ext he))
  let e := fun w : WeakSpace 𝕜 (S →ᵇ 𝕜) => unweak w s
  have hc : Continuous e := weak_eval (BoundedContinuousFunction.evalCLM 𝕜 s)
  obtain ⟨U,V,hu,hv,hx,hy,hd⟩ := t2_separation hs
  exact ⟨_,_,hu.preimage hc,hv.preimage hc,hx,hy,hd.preimage e⟩

def RelWeakCompact {I : Type*} (v : I → S →ᵇ 𝕜) : Prop :=
  IsCompact (closure (range fun i => weak (v i)))

end

def ultraEval (p : Ultrafilter S) : (S →ᵇ ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f : S →ᵇ ℝ => bLim f p
      map_add' := fun f g => bLim_of_tendsto
        ((tendsto_bLim f.norm_coe_le_norm p).add (tendsto_bLim g.norm_coe_le_norm p))
      map_smul' := fun c f => bLim_of_tendsto ((tendsto_bLim f.norm_coe_le_norm p).const_mul c) }
    1 (fun f => by rw [one_mul]; exact bLim_norm f.norm_coe_le_norm p)

theorem double_limit {I : Type*} {v : I → S →ᵇ ℝ} (h : RelWeakCompact v)
    (p : Ultrafilter S) (q : Ultrafilter I) :
    bLim (fun s => bLim (fun i => v i s) q) p = bLim (fun i => bLim (v i) p) q := by
  let F i := weak (v i)
  have hl : (↑(q.map F) : Filter _) ≤ 𝓟 (closure (range F)) := by
    rw [Ultrafilter.coe_map,le_principal_iff,Filter.mem_map]
    exact Eventually.of_forall fun i => subset_closure (mem_range_self i)
  obtain ⟨z,_,hz⟩ := IsCompact.ultrafilter_le_nhds h _ hl
  rw [Ultrafilter.coe_map] at hz
  have he (L : (S →ᵇ ℝ) →L[ℝ] ℝ) : bLim (fun i => L (v i)) q = L (unweak z) :=
    bLim_of_tendsto ((weak_eval L).continuousAt.tendsto.comp (show Tendsto F q (𝓝 z) from hz))
  have hh (s) : bLim (fun i => v i s) q = unweak z s := he (BoundedContinuousFunction.evalCLM ℝ s)
  rw [show (fun s => bLim (fun i => v i s) q) = unweak z from funext hh]
  exact (he (ultraEval p)).symm

variable [Monoid S] [DiscreteTopology S]

section
variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace Y] [FirstCountableTopology Y]

/-- A bounded separately continuous matrix on compact charts is weakly
continuous in the column variable when restricted to any set of rows. -/
theorem weak_continuous (i : S → X) (u : Y → S →ᵇ ℝ) (P : X → Y → ℝ)
    (hx : ∀ y, Continuous (fun x => P x y)) (hy : ∀ x, Continuous (P x))
    {M : ℝ} (hb : ∀ x y, ‖P x y‖ ≤ M) (he : ∀ y s, u y s = P (i s) y) :
    Continuous (fun y => weak (u y)) := by
  have hc (m : Mean S) : Continuous (fun y => m.M (u y)) := by
    obtain ⟨μ,hμ⟩ := realize m i
    have hf : Continuous (fun y => ∫ x, P x y ∂(μ : Measure X)) :=
      continuous_of_dominated (F := fun y x => P x y) (fun y => (hx y).aestronglyMeasurable)
        (fun y => Eventually.of_forall fun x => hb x y) (integrable_const M)
        (Eventually.of_forall hy)
    exact hf.congr (fun y => (hμ _ (hx y)).trans (congrArg m.M
      (BoundedContinuousFunction.ext fun s => (he y s).symm)))
  apply WeakBilin.continuous_of_continuous_eval (topDualPairing ℝ (S →ᵇ ℝ)).flip
  intro L
  obtain ⟨a,b,m,n,hL⟩ := dual_means L
  exact ((continuous_const.mul (hc m)).sub (continuous_const.mul (hc n))).congr
    (fun y => (hL (u y)).symm)

end

def WeakWAP (f : S →ᵇ ℝ) : Prop := RelWeakCompact (fun t => rightTr t f)
def WeakWAPLeft (f : S →ᵇ ℝ) : Prop := RelWeakCompact (fun t => tr t f)

theorem WeakWAP.wap {f : S →ᵇ ℝ} (h : WeakWAP f) : WAP f := fun p q => double_limit h p q

theorem WeakWAPLeft.wap {f : S →ᵇ ℝ} (h : WeakWAPLeft f) : WAP f :=
  fun p q => (double_limit h q p).symm

def asFunction {g : S → S → ℝ} {M : ℝ} (h : ∀ s t, ‖g s t‖ ≤ M) (x : chart g) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete x.val (M+M) fun a b => by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add (chart_bound h x _) (chart_bound h x _))

omit [Monoid S] in
theorem compact_chart {g : S → S → ℝ} {M : ℝ} (h : ∀ s t, ‖g s t‖ ≤ M)
    (hc : Continuous fun x => weak (asFunction h x))
    (v : S → S →ᵇ ℝ) (he : ∀ t s, v t s = g s t) : RelWeakCompact v := by
  have := chart_compact h
  have := weak_t2 (𝕜 := ℝ) (S := S)
  have hr := isCompact_range hc
  apply hr.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hr.isClosed
  rintro _ ⟨t,rfl⟩
  refine ⟨chartPoint g t,?_⟩
  exact congrArg weak (BoundedContinuousFunction.ext fun s =>
    (chartPoint_val g t s).trans (he t s).symm)

variable [Countable S] {f : S →ᵇ ℝ}

theorem WAP.weak_right (hf : WAP f) : WeakWAP f := by
  have := chart_compact (rowBound f)
  apply compact_chart (matBound f) _ _ (fun _ _ => rfl)
  refine weak_continuous (chartPoint (Function.swap (mat f))) _ (pairing f)
    (pairing_cont_left hf) (pairing_cont_right hf) pairing_bound ?_
  intro y s
  change y.val s = pairing f (chartProj _ (pure s)) y
  rw [pairing_left hf,bLim_pure]

theorem WAP.weak_left (hf : WAP f) : WeakWAPLeft f := by
  have := chart_compact (matBound f)
  apply compact_chart (rowBound f) _ _ (fun _ _ => rfl)
  refine weak_continuous (chartPoint (mat f)) _ (fun y x => pairing f x y)
    (pairing_cont_right hf) (pairing_cont_left hf) (fun y x => pairing_bound x y) ?_
  intro x t
  change x.val t = pairing f x (chartProj _ (pure t))
  rw [pairing_right hf,bLim_pure]

theorem weak_iff_double : WeakWAP f ↔ WAP f := ⟨WeakWAP.wap,WAP.weak_right⟩

theorem weak_iff_left : WeakWAP f ↔ WeakWAPLeft f :=
  ⟨fun h => h.wap.weak_left,fun h => h.wap.weak_right⟩

end Szemeredi.Amenable

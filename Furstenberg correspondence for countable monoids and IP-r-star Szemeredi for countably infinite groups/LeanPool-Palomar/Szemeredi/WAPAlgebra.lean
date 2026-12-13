module

public import Szemeredi.WAPWeak

/-! # The closed translation-invariant algebra of real WAP functions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable

section
variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]

def reindex (a : S → S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  f.compContinuous ⟨a,continuous_of_discreteTopology⟩

theorem reindex_norm (a : S → S) (f : S →ᵇ ℝ) : ‖reindex a f‖ ≤ ‖f‖ :=
  f.norm_compContinuous_le _

def along (a : S → S → S) (p : Ultrafilter S) (f : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfDiscrete (fun s => ultraEval p (reindex (a s) f))
    (‖f‖+‖f‖) fun s t => by
      rw [dist_eq_norm]
      have h (x) : ‖ultraEval p (reindex (a x) f)‖ ≤ ‖f‖ :=
        bLim_norm (fun t => f.norm_coe_le_norm (a x t)) p
      exact (norm_sub_le _ _).trans (add_le_add (h s) (h t))

def alongL (a : S → S → S) (p : Ultrafilter S) : (S →ᵇ ℝ) →L[ℝ] (S →ᵇ ℝ) :=
  LinearMap.mkContinuous
    { toFun := along a p
      map_add' := fun f g => BoundedContinuousFunction.ext fun s =>
        map_add (ultraEval p) (reindex (a s) f) (reindex (a s) g)
      map_smul' := fun c f => BoundedContinuousFunction.ext fun s =>
        map_smul (ultraEval p) c (reindex (a s) f) }
    1 (fun f => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).mpr fun s =>
        bLim_norm (fun t => f.norm_coe_le_norm (a s t)) p)

omit [DiscreteTopology S] in
theorem ultraEval_mul (p : Ultrafilter S) (f g : S →ᵇ ℝ) :
    ultraEval p (f*g) = ultraEval p f * ultraEval p g :=
  bLim_of_tendsto ((tendsto_bLim f.norm_coe_le_norm p).mul (tendsto_bLim g.norm_coe_le_norm p))

theorem alongL_mul (a : S → S → S) (p : Ultrafilter S) (f g : S →ᵇ ℝ) :
    alongL a p (f*g) = alongL a p f * alongL a p g :=
  BoundedContinuousFunction.ext fun s => ultraEval_mul p (reindex (a s) f) (reindex (a s) g)

omit [TopologicalSpace S] [DiscreteTopology S] in
theorem bLim_map {I : Type*} {f : S → ℝ}
    (a : I → S) (p : Ultrafilter I) {C : ℝ} (hc : ∀ x, ‖f x‖ ≤ C) :
    bLim f (p.map a) = bLim (fun i => f (a i)) p := by
  have ht := tendsto_bLim hc (p.map a)
  rw [Ultrafilter.coe_map] at ht
  exact (bLim_of_tendsto (show Tendsto (fun i => f (a i)) p (𝓝 (bLim f (p.map a))) from
    ht.comp (show Tendsto a p (Filter.map a p) from le_rfl))).symm

end

variable {S : Type*} [Monoid S] [TopologicalSpace S] [DiscreteTopology S] {f g : S →ᵇ ℝ}

def test (p q : Ultrafilter S) :=
  (ultraEval p).comp (alongL (· * ·) q) - (ultraEval q).comp (alongL (fun t s => s*t) p)

theorem test_iff : WAP f ↔ ∀ p q, test p q f = 0 :=
  ⟨fun h p q => sub_eq_zero.mpr (h p q),fun h p q => sub_eq_zero.mp (h p q)⟩

theorem closed_wap : IsClosed {f : S →ᵇ ℝ | WAP f} := by
  simp only [test_iff,ofPred_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun q =>
    isClosed_eq (test p q).continuous continuous_const

theorem WAP.add (hf : WAP f) (hg : WAP g) : WAP (f+g) := by
  rw [test_iff] at hf hg ⊢
  intro p q
  rw [map_add,hf,hg,zero_add]

theorem WAP.mul (hf : WAP f) (hg : WAP g) : WAP (f*g) := by
  intro p q
  change ultraEval p (alongL (· * ·) q (f*g)) = ultraEval q (alongL (fun t s => s*t) p (f*g))
  rw [alongL_mul,alongL_mul,ultraEval_mul,ultraEval_mul]
  exact congrArg₂ (· * ·) (hf p q) (hg p q)

theorem WAP.left (hf : WAP f) (a : S) : WAP (tr a f) := by
  intro p q
  have h := hf (p.map (a * ·)) q
  rw [bLim_map _ _ (fun s => bLim_norm (fun t => f.norm_coe_le_norm (s*t)) q)] at h
  simp_rw [bLim_map (a * ·) p (fun s => f.norm_coe_le_norm (s*_))] at h
  simpa only [tr_apply,mul_assoc] using h

theorem WAP.right (hf : WAP f) (a : S) : WAP (rightTr a f) := by
  intro p q
  have h := hf p (q.map (· * a))
  rw [bLim_map _ _ (fun t => bLim_norm (fun s => f.norm_coe_le_norm (s*t)) p)] at h
  simp_rw [bLim_map (· * a) q (fun t => f.norm_coe_le_norm (_*t))] at h
  change bLim (fun s => bLim (fun t => f (s*t*a)) q) p =
    bLim (fun t => bLim (fun s => f (s*t*a)) p) q
  simpa only [mul_assoc] using h

def wapAlgebra (S : Type*) [Monoid S] [TopologicalSpace S] [DiscreteTopology S] :
    Subalgebra ℝ (S →ᵇ ℝ) where
  carrier := {f | WAP f}
  mul_mem' := WAP.mul
  add_mem' := WAP.add
  algebraMap_mem' r := by
    have h : algebraMap ℝ (S →ᵇ ℝ) r = BoundedContinuousFunction.const S r := by
      ext
      simp
    rw [h]
    exact wap_const _
  zero_mem' := wap_const _
  one_mem' := wap_const _

end Szemeredi.Amenable

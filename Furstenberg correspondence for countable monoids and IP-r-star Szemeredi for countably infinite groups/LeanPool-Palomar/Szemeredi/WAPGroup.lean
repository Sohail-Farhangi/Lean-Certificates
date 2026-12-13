module
public import Szemeredi.WAPMinimal

/-! # The Ryll–Nardzewski conclusion for a countable discrete group -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace
open scoped Topology BoundedContinuousFunction
namespace Szemeredi.Amenable.Ryll

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]

def point (a : G) : Mean G where
  M := (BoundedContinuousFunction.evalCLM ℝ a (β := ℝ)).toLinearMap
  normed := rfl
  mono := fun _ _ h => h a

def average (F : Finset G) (hF : F.Nonempty) : Mean G where
  M := {
    toFun f := (∑ s ∈ F, f s) / F.card
    map_add' := fun f g => by simp [Finset.sum_add_distrib,add_div]
    map_smul' := fun c f => by simp [smul_eq_mul]; rw [← Finset.mul_sum,mul_div_assoc] }
  normed := by
    have hn : (F.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hF).ne'
    simp [hn]
  mono f g h := div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

theorem smooth_blend (q p : Mean G) (f : G →ᵇ ℝ) (s : G) :
    smooth (blend q p) f s = q.M (tr s (smooth p f)) := by
  change q.M (smooth p (tr s f)) = _
  apply congrArg q.M
  ext t
  rw [smooth_apply,tr_tr]
  rfl

def body (f : G →ᵇ ℝ) : Set (G → ℝ) := range fun p => ⇑(smooth p f)

theorem body_compact (f : G →ᵇ ℝ) : IsCompact (body f) := by
  classical
  have hw (x : G → ℝ) : ∃ p : Mean G, x ∈ body f → ⇑(smooth p f) = x := by
    by_cases h : x ∈ body f
    · obtain ⟨p,hp⟩ := h
      exact ⟨p,fun _ => hp⟩
    exact ⟨point 1,fun hx => (h hx).elim⟩
  choose q hq using hw
  refine isCompact_iff_ultrafilter_le_nhds.mpr fun u hu => ?_
  obtain ⟨p,hp⟩ := ultralimit_means q u
  refine ⟨_,mem_range_self (f := fun p => ⇑(smooth p f)) p,?_⟩
  rw [le_principal_iff] at hu
  change Tendsto id u (𝓝 ⇑(smooth p f))
  refine tendsto_pi_nhds.mpr fun s => (hp (tr s f)).congr' ?_
  filter_upwards [hu] with x hx
  exact congrFun (hq x hx) s

theorem body_stable (f : G →ᵇ ℝ) : Stable (body f) := by
  rintro a _ ⟨p,rfl⟩
  exact ⟨blend (point a) p,funext fun s => smooth_blend _ _ _ _⟩

variable [Countable G]

theorem body_separable {f : G →ᵇ ℝ} (hf : WAP f) :
    ∃ V : Set (G →ᵇ ℝ), IsSeparable V ∧ ∀ x ∈ body f, ∃ v ∈ V, ⇑v = x := by
  let R := range fun t => rightTr t f
  have hs : IsSeparable (↑(Submodule.span ℝ R) : Set (G →ᵇ ℝ)) :=
    (Set.countable_range _).isSeparable.span
  have hb : convexHull ℝ R ⊆ (Submodule.span ℝ R : Set (G →ᵇ ℝ)) :=
    convexHull_min Submodule.subset_span (Submodule.span ℝ R).convex
  refine ⟨_,hs.closure,?_⟩
  rintro _ ⟨q,rfl⟩
  exact ⟨_,closure_mono hb (smooth_in_hull hf q),rfl⟩

omit [Countable G] in
theorem no_drop (p : Mean G)
    (hp : ∀ q : Mean G, supportValue p ≤ supportValue (blend q p))
    (f : G →ᵇ ℝ) {x : G → ℝ} (hx : x ∈ body (smooth p f)) {c : ℝ}
    (hc : c < supportValue p f) (F : Finset G) (hF : ∀ t, ∃ a ∈ F, x (t*a) ≤ c) : False := by
  obtain ⟨q,rfl⟩ := hx
  let r := supportValue p f
  have hb (t : G) : smooth q (smooth p f) t ≤ r := by
    rw [smooth_apply,← smooth_blend]
    exact (le_supportValue (blend q p) _ _).trans (blend_le q p f)
  obtain ⟨a,ha,_⟩ := hF 1
  have hn : F.Nonempty := ⟨a,ha⟩
  have hn' : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  let m := average F hn
  have hle : r ≤ r - (r-c) / F.card := by
    refine (hp (blend m q) f).trans (supportValue_le _ _ ?_)
    intro t
    change smooth (blend (blend m q) p) f t ≤ _
    rw [smooth_blend]
    change smooth (blend m q) (smooth p f) t ≤ _
    rw [smooth_blend]
    change (∑ s ∈ F, smooth q (smooth p f) (t*s)) / F.card ≤ _

    obtain ⟨b,hbF,hb'⟩ := hF t
    have hsmall : r - c ≤ ∑ s ∈ F, (r - smooth q (smooth p f) (t*s)) := by
      exact (sub_le_sub_left hb' r).trans
        (Finset.single_le_sum (f := fun s => r - smooth q (smooth p f) (t*s))
          (fun s _ => sub_nonneg.mpr (hb _)) hbF)
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hsmall
    apply (div_le_iff₀ hn').mpr
    rw [sub_mul,div_mul_cancel₀ _ hn'.ne']
    linarith
  exact (sub_lt_self r (div_pos (sub_pos.mpr hc) hn')).not_ge hle

/-- A minimal support mean is left invariant on every WAP observable. -/
theorem constant (p : Mean G)
    (hp : ∀ q : Mean G, supportValue p ≤ supportValue (blend q p))
    {f : G →ᵇ ℝ} (hf : WAP f) (t : G) : p.M (tr t f) = supportValue p f := by
  obtain ⟨V,hV,hv⟩ := body_separable (hf.smooth p)
  obtain ⟨H,hm⟩ := minimal (body_compact (smooth p f))
    ⟨_,mem_range_self (f := fun q => ⇑(smooth q (smooth p f))) (point 1)⟩
    (body_stable (smooth p f))
  obtain ⟨hK,_,⟨x,hx⟩,_⟩ := hm.prop
  have hvH := fun y (hy : y ∈ H) => hv y (hK hy)
  have hconst (s : G) : supportValue p f ≤ x s := by
    by_contra! h
    obtain ⟨c,hsc,hc⟩ := exists_between h
    obtain ⟨F,hF⟩ := low hm hV hvH hx hsc
    exact no_drop p hp f (hK hx) hc F hF
  obtain ⟨q,hq⟩ := hK hx

  have hval (s : G) : (blend q p).M (tr s f) = supportValue p f := by
    refine le_antisymm ((le_supportValue _ _ _).trans (blend_le _ _ _)) ?_
    rw [← hq] at hconst
    change supportValue p f ≤ smooth (blend q p) f s
    rw [smooth_blend]
    exact hconst s
  have hneg (s : G) : (blend q p).M (tr s (-f)) = -supportValue p f := by
    change (blend q p).M (-tr s f) = _
    rw [map_neg,hval]
  have hb := (le_supportValue p (-f) t).trans
    ((hp q (-f)).trans (supportValue_le _ _ fun s => (hneg s).le))
  change p.M (-tr t f) ≤ _ at hb
  rw [map_neg,neg_le_neg_iff] at hb
  exact le_antisymm (le_supportValue _ _ _) hb


omit [Countable G] in
theorem wap_inverse {f : G →ᵇ ℝ} (hf : WAP f) : WAP (reindex Inv.inv f) := by
  intro p q
  have h := hf (q.map Inv.inv) (p.map Inv.inv)
  rw [bLim_map _ _ (fun s => bLim_norm (fun t => f.norm_coe_le_norm (s*t)) _),
    bLim_map _ _ (fun t => bLim_norm (fun s => f.norm_coe_le_norm (s*t)) _)] at h
  simp_rw [bLim_map Inv.inv p (fun t => f.norm_coe_le_norm (_*t)),
    bLim_map Inv.inv q (fun s => f.norm_coe_le_norm (s*_))] at h
  change bLim (fun s => bLim (fun t => f (s*t)⁻¹) q) p =
    bLim (fun t => bLim (fun s => f (s*t)⁻¹) p) q
  simpa only [mul_inv_rev] using h.symm

def flip (p : Mean G) : Mean G where
  M := {
    toFun f := p.M (reindex Inv.inv f)
    map_add' := fun f g => map_add p.M (reindex Inv.inv f) (reindex Inv.inv g)
    map_smul' := fun c f => map_smul p.M c (reindex Inv.inv f) }
  normed := p.normed
  mono := fun _ _ h => p.mono _ _ fun s => h s⁻¹

def restrict (p : Mean G) : WAPMean G where
  M := p.M.comp (weakAlgebra G).toSubmodule.subtype
  normed := p.normed
  positive := fun f h => (map_zero p.M).symm.le.trans (p.mono 0 f.val h)

/-- Existence and uniqueness for the intrinsic WAP algebra of a countable
discrete group. No invariant mean on all bounded functions is assumed. -/
theorem invariant (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] : ∃ m : WAPMean G, m.Invariant ∧
      ∀ n : WAPMean G, n.Left → ∀ f, n.M f = m.M f := by
  obtain ⟨p,hp⟩ := minimal_mean G
  have hl (f : G →ᵇ ℝ) (hf : WAP f) (a : G) : p.M (tr a f) = p.M f := by
    have h : tr 1 f = f := by ext x; simp [tr_apply]
    exact (constant p hp hf a).trans ((constant p hp hf 1).symm.trans (congrArg p.M h))
  have h₁ : (restrict p).Left := fun s f => hl f.val (WeakWAP.wap f.prop) s
  have h₂ : (restrict (flip p)).Right := by
    intro a f
    change p.M (reindex Inv.inv (rightTr a f.val)) = p.M (reindex Inv.inv f.val)
    refine Eq.trans ?_ (hl _ (wap_inverse (WeakWAP.wap f.prop)) a⁻¹)
    apply congrArg p.M
    ext s
    change f.val (s⁻¹*a) = f.val (a⁻¹*s)⁻¹
    rw [mul_inv_rev,inv_inv]
  have he (w) := WAPMean.unique h₂ h₁ w
  refine ⟨restrict (flip p),⟨?_,h₂⟩,fun _ hn w => (WAPMean.unique h₂ hn w).symm⟩
  intro s f
  exact (he _).trans ((h₁ s f).trans (he f).symm)

theorem invariant_mean (G : Type*) [Group G] [TopologicalSpace G] [DiscreteTopology G]
    [Countable G] : ∃ p : Mean G, WAPInvariant p := by
  obtain ⟨m,hm,_⟩ := invariant G
  obtain ⟨n,hn,_⟩ := WAPMean.extend_invariant hm
  exact ⟨n,hn⟩

end Szemeredi.Amenable.Ryll

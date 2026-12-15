module

public import NilBohr.HKMSplitCocycle
public import NilBohr.ComponentsLocalRoots
public import NilBohr.HKMKernel

/-! # Compact subgroups near the identity lift through local central extensions -/

@[expose] public section
noncomputable section
namespace NilBohr.HKM.LocalExtension

open Filter Set Function Topology
variable {G Q ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] {π : G →* Q} [Fintype ι]

namespace Coordinates

variable (c : Coordinates π ι)

def fault (x y : Q) := (c.e (c.s x * c.s y)).2

omit [IsTopologicalGroup Q] in
theorem near_mul (r : ℝ) (hr : 0 < r) :
    ∃ V ∈ 𝓝 (1 : Q), ∀ x ∈ V, ∀ y ∈ V,
      ContinuousAt (uncurry c.fault) (x,y) ∧ ‖c.fault x y‖ ≤ r ∧
        c.s x * c.s y = c.s (x*y) * c.j (c.fault x y) := by
  have ht : Continuous (fun x : Q => (x,(0 : ι → ℝ))) := continuous_id.prodMk continuous_const
  have hp : ∀ᶠ x in 𝓝 (1 : Q), π (c.s x) = x := by
    filter_upwards [ht.continuousAt.preimage_mem_nhds (c.e.open_target.mem_nhds c.target)]
      with x hx
    rw [← c.proj,c.s_eq,c.e.right_inv hx]
  let t := ((1 : Q),(1 : Q))
  let f := fun p : Q × Q => c.s p.1 * c.s p.2
  have hcf : ∀ᶠ p in 𝓝 t, ContinuousAt f p := by
    filter_upwards [(continuous_fst.tendsto t).eventually c.s_cont,
      (continuous_snd.tendsto t).eventually c.s_cont] with p ha hb
    exact (ha.comp continuousAt_fst).mul (hb.comp continuousAt_snd)
  have hft : f t = 1 := by simp [f,t,c.s_zero]
  have hfe := (show Tendsto f (𝓝 t) (𝓝 1) by rw [← hft]; exact hcf.self_of_nhds).eventually
    (c.e.open_source.eventually_mem c.src)
  have hcont : ∀ᶠ p in 𝓝 t, ContinuousAt (uncurry c.fault) p := by
    filter_upwards [hcf,hfe] with p hc he
    exact ((c.e.continuousAt he).comp hc).snd
  have he0 : uncurry c.fault t = 0 := by simp [uncurry,fault,t,c.s_zero,c.zero]
  have hm := (show Tendsto (uncurry c.fault) (𝓝 t) (𝓝 0) by rw [← he0]; exact hcont.self_of_nhds) (Metric.ball_mem_nhds _ hr)
  obtain ⟨A,hA,B,hB,h⟩ := mem_nhds_prod_iff.mp (inter_mem hcont (inter_mem hfe hm))
  refine ⟨_,inter_mem hp (inter_mem hA hB),?_⟩
  rintro x ⟨hx,hx',_⟩ y ⟨hy,_,hy'⟩
  obtain ⟨hc,hs,hb⟩ := h (show (x,y) ∈ A ×ˢ B from ⟨hx',hy'⟩)
  have he : c.e (c.s x * c.s y) = (x*y,c.fault x y) :=
    Prod.ext (by rw [c.proj,map_mul,hx,hy]) rfl
  exact ⟨hc,by simpa only [dist_zero_right,uncurry] using (Metric.mem_ball.mp hb).le,
    (c.e.left_inv hs).symm.trans ((congrArg c.e.symm he).trans (c.eqn _ _))⟩

omit [IsTopologicalGroup Q] [IsTopologicalGroup G] in
theorem ident (W : Set G) (hw : W ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : Q), ∃ r : ℝ, 0 < r ∧ ∀ x ∈ U, ∀ a : ι → ℝ, ‖a‖ ≤ 2*r →
      (x,a) ∈ c.e.target ∧ c.s x * c.j a ∈ W := by
  have hn : c.e.symm ⁻¹' W ∈ 𝓝 ((1 : Q),(0 : ι → ℝ)) :=
    (c.e.continuousAt_symm c.target).preimage_mem_nhds (by rwa [c.inv_zero])
  obtain ⟨U,hu,V,hv,h⟩ := mem_nhds_prod_iff.mp
    (inter_mem (c.e.open_target.mem_nhds c.target) hn)
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp hv
  refine ⟨U,hu,r/3,by positivity,fun x hx a ha => ?_⟩
  rw [← c.eqn]
  exact h (show (x,a) ∈ U ×ˢ V from ⟨hx,hr' (by rw [Metric.mem_ball,dist_zero_right]; linarith)⟩)

variable [T2Space Q]

include c in
theorem small_lift (W : Set G) (hw : W ∈ 𝓝 (1 : G)) :
    ∃ U ∈ 𝓝 (1 : Q), ∀ B : Subgroup Q, IsCompact (B : Set Q) → (B : Set Q) ⊆ U →
      ∃ l : B →* G, Continuous l ∧ (∀ b, π (l b) = b.val) ∧ ∀ b, l b ∈ W := by
  obtain ⟨U,hu,r,hr,hu'⟩ := c.ident W hw
  obtain ⟨V,hv,hv'⟩ := c.near_mul r hr
  refine ⟨U ∩ V,inter_mem hu hv,?_⟩
  intro B hb h
  let : CompactSpace B := isCompact_iff_compactSpace.mp hb
  let f := fun x y : B => c.fault x.val y.val
  have hh (x y : B) := hv' _ (h x.property).2 _ (h y.property).2
  have hf : Continuous (uncurry f) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    exact (hh p.1 p.2).1.comp (f := fun z : B × B => (z.1.val,z.2.val))
      (continuous_subtype_val.prodMap continuous_subtype_val).continuousAt
  have hs (x y : B) : c.s x.val * c.s y.val = c.s (x*y).val * c.j (f x y) := (hh x y).2.2
  have hb' (x y : B) : ‖f x y‖ ≤ r := (hh x y).2.1
  have hsum (x y z : B) : f x y + f (x*y) z = f x (y*z) + f y z := by
    have ht (a b l m n : B) := (hu' n.val (h n.property).1 (f a b + f l m)
      ((norm_add_le _ _).trans (by linarith [hb' a b,hb' l m]))).1
    apply_fun fun u => ((x*y*z).val,u) using (fun a b he => congrArg Prod.snd he)
    apply c.e.symm.injOn (ht _ _ _ _ _) (ht _ _ _ _ _)
    rw [c.eqn,c.eqn,add_comm (f x y),c.add,c.add,← mul_assoc,← hs,
      mul_assoc x y z,← mul_assoc (c.s (x*(y*z)).val),← hs,
      mul_assoc (c.s (x*y).val),← c.cent,← mul_assoc,← hs,mul_assoc,hs y z,mul_assoc]
  obtain ⟨b,hc,hb'',he⟩ := compact_split f hf hsum r hb'
  let l (x : B) := c.s x.val * c.j (-b x)
  have hmul (x y : B) : l (x*y) = l x * l y := by
    have eq : -b (x*y) = f x y + (-b x + -b y) := by rw [← neg_add,← he]; abel
    unfold l
    rw [eq,c.add,c.add,← mul_assoc,← hs]
    rw [mul_assoc _ (c.j (-b x)),← mul_assoc (c.j (-b x)),c.cent _ (c.s y.val)]
    simp only [mul_assoc]
  let j : B →* G := { toFun := l, map_one' := by
                        have e := hmul 1 1
                        rw [one_mul] at e
                        exact (mul_left_cancel ((mul_one _).trans e)).symm
                      map_mul' := hmul }
  have hl (x : B) := hu' x.val (h x.property).1 (-b x)
    (by rw [norm_neg]; linarith [hb'' x])
  have hh' (x : B) : j x = c.e.symm (x.val,-b x) := (c.eqn _ _).symm
  refine ⟨j,?_,fun x => ?_,fun x => (hl x).2⟩
  · exact (c.e.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk hc.neg) (fun x => (hl x).1)).congr fun x => (hh' x).symm
  · rw [← c.proj,hh',c.e.right_inv (hl x).1]

end Coordinates
end NilBohr.HKM.LocalExtension

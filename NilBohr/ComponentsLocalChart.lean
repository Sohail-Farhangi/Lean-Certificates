module

public import NilBohr.ComponentsExtensionDefs

/-!
# Product charts for a local central extension

The data of a section and the additive chart on the central group
give local coordinates relative to the quotient. We record the exact
form of the inverse chart, since it is used to take square roots.
-/

@[expose] public section
noncomputable section

namespace NilBohr.HKM.LocalExtension

open Function Filter Set Topology
open scoped Topology

variable {G Q A ι : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [Group Q] [TopologicalSpace Q] [AddCommGroup A] [TopologicalSpace A] [CompactSpace A]
    {L : LocalChart A ι} {π : G →* Q} {k : Multiplicative A →* G}

structure Coordinates (π : G →* Q) (ι : Type) where
  e : OpenPartialHomeomorph G (Q × (ι → ℝ))
  src : (1 : G) ∈ e.source
  zero : e 1 = (1,0)
  proj : ∀ x, (e x).1 = π x
  s : Q → G
  j : (ι → ℝ) → G
  eqn : ∀ q v, e.symm (q,v) = s q * j v
  add : ∀ u v, j (u+v) = j u * j v
  cent : ∀ u g, j u * g = g * j u
  jzero : j 0 = 1

theorem coordinates (h : LocalExtension L π k) : Nonempty (Coordinates π ι) := by
  classical
  obtain ⟨s,hs1,W,hw,hsc,hsp⟩ := h.section_exists
  let r (x : G) := (s (π x))⁻¹ * x
  have hr1 : r 1 = 1 := by simp [r,hs1]
  have hrc : ContinuousOn r (π ⁻¹' W) :=
    (hsc.comp h.hc.continuousOn (fun _ hx => hx)).inv.mul continuousOn_id
  have hu : π ⁻¹' W ∈ 𝓝 (1 : G) := h.hc.continuousAt (by rwa [map_one])
  have hloc : ∀ᶠ x in 𝓝 (1 : G), r x ∈ range k := by
    have ht : Tendsto r (𝓝 1) (𝓝 1) := by simpa only [hr1] using (hrc.continuousAt hu).tendsto
    filter_upwards [hu,ht.eventually h.hloc] with x hx he
    exact he (by unfold r; rw [map_mul,map_inv,hsp _ hx,inv_mul_cancel])
  let a (x : G) := (invFun k (r x)).toAdd
  let T := (π ⁻¹' W) ∩ r ⁻¹' range k
  have ht : T ∈ 𝓝 (1 : G) := inter_mem hu hloc
  have ha (x : G) (hx : x ∈ T) : k (Multiplicative.ofAdd (a x)) = r x :=
    invFun_eq hx.2
  have ha1 : a 1 = 0 := by
    apply (show Injective (fun u => k (Multiplicative.ofAdd u)) from
      h.hi.comp Multiplicative.ofAdd.injective)
    change k (Multiplicative.ofAdd (a 1)) = k 1
    rw [ha _ (mem_of_mem_nhds ht),hr1,map_one]
  have hac : ContinuousOn a T := by
    have emb : IsEmbedding (fun u => k (Multiplicative.ofAdd u)) :=
      (show Continuous (fun u => k (Multiplicative.ofAdd u)) from h.hk).isClosedEmbedding
        (h.hi.comp Multiplicative.ofAdd.injective) |>.isEmbedding
    exact emb.continuousOn_iff.mpr ((hrc.mono inter_subset_left).congr ha)
  have hq : L.e 0 = 0 := (congrFun L.agree _).symm.trans L.q.map_zero
  have ht0 : 0 ∈ L.e.target := hq ▸ L.e.map_source L.source
  let V := interior T ∩ a ⁻¹' L.e.target
  have hv : IsOpen V := (hac.mono interior_subset).isOpen_inter_preimage
    isOpen_interior L.e.open_target
  have h1 : (1 : G) ∈ V := ⟨mem_interior_iff_mem_nhds.mpr ht, by
    change a 1 ∈ L.e.target; rw [ha1]; exact ht0⟩
  let e (x : G) := (π x,L.e.symm (a x))
  let j (v : ι → ℝ) := k (Multiplicative.ofAdd (L.q v))
  let l (z : Q × (ι → ℝ)) := s z.1 * j z.2
  have hj : Continuous j := h.hk.comp L.continuous
  let P := interior W ×ˢ L.e.source
  have hc : ContinuousOn l P := (hsc.comp continuous_fst.continuousOn
    (fun z (hx : z ∈ P) => interior_subset hx.1)).mul (hj.comp continuous_snd).continuousOn
  let U := P ∩ l ⁻¹' V
  have hu' : IsOpen U := hc.isOpen_inter_preimage (isOpen_interior.prod L.e.open_source) hv
  have heq (x : G) (hx : x ∈ V) : l (e x) = x := by
    change s (π x) * k (Multiplicative.ofAdd (L.q (L.e.symm (a x)))) = x
    rw [show L.q (L.e.symm (a x)) = a x from
      (congrFun L.agree _).trans (L.e.right_inv hx.2),ha _ (interior_subset hx.1)]
    exact mul_inv_cancel_left _ _
  have hec : ContinuousOn e V := h.hc.continuousOn.prodMk
    (L.e.continuousOn_symm.comp (hac.mono (inter_subset_left.trans interior_subset))
      (fun _ hx => hx.2))
  let B := V ∩ e ⁻¹' U
  have hb : IsOpen B := hec.isOpen_inter_preimage hv hu'
  have hr (z : Q × (ι → ℝ)) (hz : z ∈ U) : e (l z) = z := by
    have hp : π (l z) = z.1 := by
      unfold l j
      rw [map_mul,hsp _ (interior_subset hz.1.1),h.hker,mul_one]
    have he : a (l z) = L.q z.2 := by
      apply Multiplicative.ofAdd.injective
      apply h.hi
      rw [ha _ (interior_subset hz.2.1)]
      unfold r
      rw [hp]
      exact inv_mul_cancel_left _ _
    apply Prod.ext hp
    change L.e.symm (a (l z)) = z.2
    rw [he,show L.q z.2 = L.e z.2 from congrFun L.agree _,L.e.left_inv hz.1.2]
  have he0 : e 1 = (1,0) := by
    unfold e
    rw [map_one,ha1,← hq,L.e.left_inv L.source]
  have hb1 : (1 : G) ∈ B := by
    refine ⟨h1,?_,?_⟩
    · rw [he0]
      exact ⟨mem_interior_iff_mem_nhds.mpr hw,L.source⟩
    · change l (e 1) ∈ V
      rwa [heq _ h1]
  let d : OpenPartialHomeomorph G (Q × (ι → ℝ)) :=
    { toFun := e
      invFun := l
      source := B
      target := U
      map_source' := fun _ hx => hx.2
      map_target' := fun z hz => ⟨hz.2,by change e (l z) ∈ U; rwa [hr z hz]⟩
      left_inv' := fun x hx => heq x hx.1
      right_inv' := hr
      open_source := hb
      open_target := hu'
      continuousOn_toFun := hec.mono inter_subset_left
      continuousOn_invFun := hc.mono inter_subset_left }
  exact ⟨d,hb1,he0,fun _ => rfl,s,j,fun _ _ => rfl,by intro u v; simp [j],
    fun _ _ => h.hcent _ _,by simp [j]⟩

/-- The section and the central additive chart give charts in the
product of the base model and the vector space of the kernel. -/
theorem chart (E : Type) [TopologicalSpace E] [ChartedSpace E Q]
    (h : LocalExtension L π k) : Nonempty (ChartedSpace (E × (ι → ℝ)) G) := by
  obtain ⟨c⟩ := h.coordinates
  let b := (chartAt E (1 : Q)).prod (OpenPartialHomeomorph.refl (ι → ℝ))
  let d := c.e.trans b
  have hd : (1 : G) ∈ d.source := by
    refine ⟨c.src,?_⟩
    change c.e 1 ∈ b.source
    rw [c.zero]
    exact ⟨mem_chart_source E _,Set.mem_univ _⟩
  let e (x : G) := (Homeomorph.mulLeft x⁻¹).toOpenPartialHomeomorph.trans d
  refine ⟨{
    atlas := range e
    chartAt := e
    mem_chart_source := ?_
    chart_mem_atlas := fun _ => mem_range_self _
  }⟩
  intro x
  exact ⟨Set.mem_univ _,show x⁻¹*x ∈ d.source by rwa [inv_mul_cancel]⟩

end NilBohr.HKM.LocalExtension

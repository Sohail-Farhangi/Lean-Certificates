module

public import NilBohr.HKMMaxima

/-!
# A continuous lift of nearby points

The quotient by the top group is open. Near the graph of this quotient,
the local coordinates give a continuous choice of a point in each fiber,
equal to the original point on the graph. Thus small continuous maps of
the base have small continuous lifts.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] {d : ℕ} {T : X ≃ₜ X} {H : FiniteOrder T d}
    {R : Y ≃ₜ Y} {π : X → Y} {ι : Type}

theorem near_diagonal (H : FiniteOrder T d) (W : Set (FiberGroup H)) (hw : W ∈ 𝓝 0) :
    ∃ U : Set (X × X), IsOpen U ∧ (∀ x, (x,x) ∈ U) ∧
      ∀ x y b, (x,y) ∈ U → (x,act b y) ∈ U → b ∈ W := by
  obtain ⟨W',hs,ho,h0⟩ := mem_nhds_iff.mp hw
  let j := fun p : (X × X) × FiberGroup H => (p.1,p.1.1,act p.2 p.1.2)
  have hj : Continuous j := continuous_fst.prodMk ((continuous_fst.comp continuous_fst).prodMk
    (act_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst))))
  let bad := j '' (univ ×ˢ W'ᶜ)
  have hb : IsClosed bad := ((isCompact_univ.prod ho.isClosed_compl.isCompact).image hj).isClosed
  have h : diagonal X ×ˢ diagonal X ⊆ badᶜ := by
    rintro _ ⟨h₁,h₂⟩ ⟨⟨⟨x,y⟩,b⟩,⟨_,hn⟩,rfl⟩
    have he : act b y = y := (Eq.symm (show x = act b y from h₂)).trans h₁
    have hz : b = 0 := act_free (b := (0 : FiberGroup H)) he
    exact hn (hz.symm ▸ h0)
  obtain ⟨U,V,hU,hV,hu,hv,hgood⟩ :=
    generalized_tube_lemma isClosed_diagonal.isCompact isClosed_diagonal.isCompact hb.isOpen_compl h
  refine ⟨U ∩ V,hU.inter hV,fun _ => ⟨hu rfl,hv rfl⟩,?_⟩
  intro x y b hy hb
  apply hs
  by_contra hnot
  exact hgood (show ((x,y),(x,act b y)) ∈ U ×ˢ V from ⟨hy.1,hb.2⟩)
    ⟨((x,y),b),⟨mem_univ _,hnot⟩,rfl⟩

namespace TopFactor

variable (P : TopFactor H R π)
include P

omit [Nonempty X] in
theorem isOpenMap : IsOpenMap π := by
  intro U hu
  have hp := P.cont.isClosedMap.isQuotientMap P.cont P.onto
  rw [← hp.isOpen_preimage]
  have he : π ⁻¹' (π '' U) = ⋃ b : FiberGroup H, (act b) ⁻¹' U := by
    ext x
    constructor
    · rintro ⟨y,hy,he⟩
      obtain ⟨b,hb⟩ := P.fiber he
      exact mem_iUnion.mpr ⟨b,show act b x ∈ U from hb.symm ▸ hy⟩
    · intro hx
      obtain ⟨b,hb⟩ := mem_iUnion.mp hx
      exact ⟨_,hb,P.act_proj b x⟩
  rw [he]
  exact isOpen_iUnion fun b => hu.preimage b.toMul.cont

variable [Fintype ι]

/-- Local section near the entire graph of the quotient. -/
theorem section_exists (L : LocalChart (FiberGroup H) ι) :
    ∃ S : Set (X × Y), IsOpen S ∧ (∀ x, (x,π x) ∈ S) ∧
      ∃ f : X × Y → X, ContinuousOn f S ∧
        (∀ x, f (x,π x) = x) ∧ ∀ p ∈ S, π (f p) = p.2 := by
  obtain ⟨u,hu,V,hV,hv,W,hw,hcoord⟩ := local_coordinates L
  obtain ⟨D,hD,hd,hnear⟩ := near_diagonal H W hw
  have ho := hD.inter hV
  have hsub : diagonal X ⊆ D ∩ V := by rintro ⟨x,y⟩ (h : x = y); subst y; exact ⟨hd x,hv x⟩
  obtain ⟨U,hU,hdiag,hcl⟩ := normal_exists_closure_subset isClosed_diagonal ho hsub
  let j := Prod.map (id : X → X) π
  have hj : Continuous j := continuous_id.prodMap P.cont
  let g := fun p : X × X => act (-(L.q (u p))) p.2
  have hg : Continuous g := act_cont.comp ((L.continuous.comp u.continuous).neg.prodMk continuous_snd)
  have hunique {p q : X × X} (hp : p ∈ closure U) (hq : q ∈ closure U) (he : j p = j q) :
      g p = g q := by
    obtain ⟨x,y⟩ := p
    obtain ⟨w,z⟩ := q
    have hx : x = w := congrArg Prod.fst he
    subst w
    obtain ⟨b,hb⟩ := P.fiber (show π z = π y from (congrArg Prod.snd he).symm)
    have hW : b ∈ W := hnear x y b (hcl hp).1 (hb.symm ▸ (hcl hq).1)
    have h := hcoord x y z (hcl hp).2 (hcl hq).2 b hW hb.symm
    change act (-(L.q (u (x,y)))) y = act (-(L.q (u (x,z)))) z
    rw [h,← hb,← act_add,show -(L.q (u (x,y)) + b) + b = -(L.q (u (x,y))) by abel]
  let S := j '' U
  have hS : IsOpen S := (IsOpenMap.id.prodMap P.isOpenMap) U hU
  let f := fun p : X × Y => g (Classical.epsilon (fun a => a ∈ U ∧ j a = p))
  have heq (p : X × X) (hp : p ∈ closure U) (hs : j p ∈ S) : f (j p) = g p := by
    have h := Classical.epsilon_spec (show ∃ a, a ∈ U ∧ j a = j p from hs)
    exact hunique (subset_closure h.1) hp h.2
  have hdiag' (x : X) : (x,π x) ∈ S := ⟨(x,x),hdiag rfl,rfl⟩
  refine ⟨S,hS,hdiag',f,?_,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict,continuous_iff_isClosed]
    intro A hA
    have h : (S.domRestrict f) ⁻¹' A = Subtype.val ⁻¹' (j '' (closure U ∩ g ⁻¹' A)) := by
      ext p
      obtain ⟨p,hp⟩ := p
      obtain ⟨a,ha,rfl⟩ := hp
      constructor
      · intro hm
        exact ⟨a,⟨subset_closure ha,show g a ∈ A from (heq _ (subset_closure ha) ⟨a,ha,rfl⟩) ▸
          (show f (j a) ∈ A from hm)⟩,rfl⟩
      · rintro ⟨b,⟨hb,hba⟩,he⟩
        change f (j a) ∈ A
        rw [heq a (subset_closure ha) ⟨a,ha,rfl⟩,hunique (subset_closure ha) hb he.symm]
        exact hba
    rw [h]
    exact (hj.isClosedMap _ (isClosed_closure.inter (hA.preimage hg))).preimage continuous_subtype_val
  · intro x
    change f (j (x,x)) = x
    rw [heq (x,x) (subset_closure (hdiag (show (x,x) ∈ diagonal X from rfl))) (hdiag' x)]
    simp [g,hu,act_zero]
  · rintro _ ⟨p,hp,rfl⟩
    rw [heq p (subset_closure hp) ⟨p,hp,rfl⟩]
    exact P.act_proj _ _


/-- An arbitrary sufficiently small continuous self-map of the base
has a continuous lift in a prescribed compact-open neighborhood. -/
theorem small_continuous_lift [CompactSpace Y] (L : LocalChart (FiberGroup H) ι)
    (U : Set C(X,X)) (hU : U ∈ 𝓝 (ContinuousMap.id X)) :
    ∃ V ∈ 𝓝 (ContinuousMap.id Y), ∀ g ∈ V, ∃ φ ∈ U, Semiconj π φ g := by
  obtain ⟨S,hS,hπ,f,hf,hid,hproj⟩ := P.section_exists L
  let j := fun p : C(Y,Y) × X => (p.2,p.1 (π p.2))
  have hj : Continuous j := continuous_snd.prodMk (continuous_eval.comp
    (continuous_fst.prodMk (P.cont.comp continuous_snd)))
  have hsub : {ContinuousMap.id Y} ×ˢ (univ : Set X) ⊆ j ⁻¹' S := by
    rintro ⟨g,x⟩ ⟨(he : g = _),_⟩
    subst g
    exact hπ x
  obtain ⟨V,W,hV,_,hv,hw,hgood⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hS.preimage hj) hsub
  let F := fun (g : C(Y,Y)) (x : X) => f (x,g (π x))
  let G := fun (g : C(Y,Y)) => ContinuousMap.mkD (F g) (ContinuousMap.id X)
  have hFc : ContinuousOn (uncurry F) (V ×ˢ univ) :=
    hf.comp hj.continuousOn (fun _ hp => hgood ⟨hp.1,hw hp.2⟩)
  have hGc : ContinuousOn G V := ContinuousMap.continuousOn_mkD_of_uncurry F _ hFc
  have hF (g : C(Y,Y)) (hg : g ∈ V) : Continuous (F g) :=
    hFc.comp_continuous (Continuous.prodMk_right g) (fun _ => ⟨hg,trivial⟩)
  have h0 : ContinuousMap.id Y ∈ V := hv rfl
  have hG : G (ContinuousMap.id Y) = ContinuousMap.id X := by
    unfold G
    rw [ContinuousMap.mkD_of_continuous (hF _ h0)]
    exact ContinuousMap.ext hid
  have hpre : G ⁻¹' U ∈ 𝓝 (ContinuousMap.id Y) :=
    (hGc.continuousAt (hV.mem_nhds h0)).preimage_mem_nhds (by rw [hG]; exact hU)
  refine ⟨_,inter_mem (hV.mem_nhds h0) hpre,?_⟩
  intro g hg
  refine ⟨G g,hg.2,?_⟩
  unfold G
  rw [ContinuousMap.mkD_of_continuous (hF _ hg.1)]
  intro x
  exact hproj (j (g,x)) (hgood ⟨hg.1,hw (mem_univ x)⟩)


omit P [TopologicalSpace Y] [T2Space Y] [Fintype ι] in
private theorem correction_neighborhood (H : FiniteOrder T d)
    (D : Set C(X,X)) (hD : D ∈ 𝓝 (ContinuousMap.id X)) :
    ∃ U ∈ 𝓝 (0 : FiberGroup H), ∃ V ∈ 𝓝 (ContinuousMap.id X),
      ∀ f : C(X,FiberGroup H), (∀ x, f x ∈ U) → ∀ φ ∈ V,
        ∀ ψ : C(X,X), (∀ x, ψ x = act (f x) (φ x)) → ψ ∈ D := by
  let j := fun p : C(X,FiberGroup H) × C(X,X) =>
    (⟨correct p.2 p.1,act_cont.comp (p.1.continuous.prodMk p.2.continuous)⟩ : C(X,X))
  have hj : Continuous j := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact act_cont.comp ((continuous_eval.comp
      ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
      (continuous_eval.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  let c := ContinuousMap.const X (0 : FiberGroup H)
  have h : j ⁻¹' D ∈ 𝓝 (c,ContinuousMap.id X) :=
    hj.continuousAt.preimage_mem_nhds hD
  obtain ⟨A,hA,V,hV,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨⟨K,U⟩,⟨_,hU⟩,hK⟩ := (basis_sets (𝓝 (0 : FiberGroup H))).nhds_continuousMapConst.mem_iff.mp hA
  refine ⟨U,hU,V,hV,?_⟩
  intro f hf φ hφ ψ hψ
  have he : ψ = j (f,φ) := ContinuousMap.ext hψ
  rw [he]
  exact hsub (show (f,φ) ∈ A ×ˢ V from ⟨hK (show MapsTo f K U from fun x _ => hf x),hφ⟩)

/-- The projection of nilspace translations onto the lower-order
translation group is open at the identity, in the compact-open topology. -/
theorem open_projection [CompactSpace Y] (L : LocalChart (FiberGroup H) ι)
    (D : Set C(X,X)) (hD : D ∈ 𝓝 (ContinuousMap.id X)) :
    ∃ V ∈ 𝓝 (ContinuousMap.id Y), ∀ g : Y ≃ₜ Y, (⟨g,g.continuous⟩ : C(Y,Y)) ∈ V →
      ShortTest R d g → ShortTest R d g.symm →
      ∃ ψ : X ≃ₜ X, (⟨ψ,ψ.continuous⟩ : C(X,X)) ∈ D ∧
        Translation (dynamical T H.minimal d H.order) ψ ∧ Semiconj π ψ g := by
  obtain ⟨U,hU,B,hB,hgood⟩ := correction_neighborhood H D hD
  obtain ⟨A,hA,hlift⟩ := P.lift L U hU
  obtain ⟨V,hV,h⟩ := P.small_continuous_lift L _ (inter_mem hA hB)
  refine ⟨V,hV,?_⟩
  intro g hg ht ht'
  obtain ⟨φ,hφ,he⟩ := h _ hg
  obtain ⟨ψ,hψ,hp,f,hf,hb,hcorr⟩ := hlift φ hφ.1 g ht ht' he
  exact ⟨ψ,hgood ⟨f,hf⟩ hb φ hφ.2 _ hcorr,hψ,hp⟩

end TopFactor

end NilBohr.HKM

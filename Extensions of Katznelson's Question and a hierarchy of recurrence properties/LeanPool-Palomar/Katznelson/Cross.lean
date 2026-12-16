module
public import Katznelson.Relations

/-! Proof of the disjointness criterion in Section 14. -/
@[expose] public section
noncomputable section
namespace Katznelson
open Set Topology
namespace System

variable {X : Type} [TopologicalSpace X] {T : System X}

theorem covers_interior [Nonempty X] {E : Set X} (hc : IsClosed E)
    (F : Finset ℤ) (h : ∀ x, ∃ j ∈ F, T j x ∈ E) : (interior E).Nonempty := by
  by_contra he
  have hd (j : ℤ) : Dense (T j ⁻¹' Eᶜ) := by
    refine dense_iff_inter_open.mpr fun U hu hn => ?_
    by_contra hem
    have hi : T j '' U ⊆ E := by
      rintro _ ⟨x,hx,rfl⟩
      exact by_contra fun hx' => hem ⟨x,hx,hx'⟩
    exact he ((hn.image _).mono (interior_maximal hi ((T.homeo j).isOpenMap U hu)))
  have hF (G : Finset ℤ) : Dense (⋂ j ∈ G, T j ⁻¹' Eᶜ) := by
    induction G using Finset.induction_on with
    | empty => simp
    | @insert a s _ ih =>
      rw [Finset.set_biInter_insert]
      exact (hd a).inter_of_isOpen_left ih (hc.isOpen_compl.preimage (T.cont a))
  obtain ⟨x,hx⟩ := (hF F).nonempty
  obtain ⟨j,hj,hx'⟩ := h x
  exact mem_iInter₂.mp hx j hj hx'

theorem projection_open [CompactSpace X] [T2Space X]
    (hm : T.Minimal) {M : Set (X × X)} (hn : M.Nonempty) (hc : IsClosed M)
    (hi : ∀ j, MapsTo (fun z => (T j z.1,T j z.2)) M M)
    {U : Set X} (ho : IsOpen U) (hu : U.Nonempty) :
    ∃ V : Set X, IsOpen V ∧ V.Nonempty ∧ ∀ x ∈ V, ∃ y ∈ U, (x,y) ∈ M := by
  obtain ⟨u,he⟩ := hu
  have : Nonempty X := ⟨u⟩
  obtain ⟨C,hnc,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (ho.mem_nhds he)
  let E := Prod.fst '' (M ∩ (Prod.snd ⁻¹' C))
  have hE : IsClosed E :=
    ((hc.inter (hcl.preimage continuous_snd)).isCompact.image continuous_fst).isClosed
  have hs : Prod.fst '' M = univ := by
    apply Minimal.full hm (hn.image _) (hc.isCompact.image continuous_fst).isClosed
    rintro j _ ⟨z,hz,rfl⟩
    exact ⟨_,hi j hz,rfl⟩
  obtain ⟨F,hF⟩ := finite_cover hm isOpen_interior ⟨u,mem_interior_iff_mem_nhds.mpr hnc⟩
  have hw (x : X) : ∃ j ∈ F, T j x ∈ E := by
    obtain ⟨⟨x',y⟩,hz,hx⟩ := show x ∈ Prod.fst '' M by rw [hs]; trivial
    change x' = x at hx
    subst x'
    obtain ⟨j,hj',hj⟩ := hF y
    exact ⟨j,hj',_,⟨hi j hz,show T j y ∈ C from interior_subset hj⟩,rfl⟩
  refine ⟨_,isOpen_interior,covers_interior hE F hw,fun x hx => ?_⟩
  obtain ⟨⟨v,w⟩,⟨hm',hw'⟩,hv⟩ := show x ∈ E from interior_subset hx
  change v = x at hv
  subst v
  exact ⟨w,hsub hw',hm'⟩

theorem return_abs {R : Set ℕ} {U : Set X} {a b : ℤ}
    (hr : (a-b).natAbs ∈ R) (h0 : 0 ∉ R) {x : X} (ha : T a x ∈ U)
    (hb : T b x ∈ U) : T.Returns R U := by
  have hp : 0 < (a-b).natAbs := Nat.pos_of_ne_zero (by rintro h; rw [h] at hr; exact h0 hr)
  refine ⟨_,hr,hp,?_⟩
  rcases le_total b a with h|h
  · exact ⟨_,hb,by rw [← T.add, Int.natCast_natAbs, abs_of_nonneg (sub_nonneg.mpr h),
      sub_add_cancel]; exact ha⟩
  · exact ⟨_,ha,by rw [← T.add, Int.natCast_natAbs, abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, sub_add_cancel]; exact hb⟩
end System

theorem Archive.cross {D : Archive} (h0 : 0 ∉ D.forbidden)
    {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {T : System X} (hm : T.Minimal) (hbad : ¬ T.Recurrent D.forbidden) (k : ℕ) :
    Disjoint (D.relation T k false) (D.relation T k true) := by
  apply disjoint_iff_forall_ne.mpr
  rintro p hp _ hq rfl
  apply hbad
  intro U ho hu
  obtain ⟨V,hv,⟨x,hx⟩,hproj⟩ := System.projection_open (M := D.relation T k false ∩ D.relation T k true) hm ⟨p,hp,hq⟩
    ((D.relation_closed T k false).inter (D.relation_closed T k true))
    (fun j _ h => ⟨D.relation_invariant T k false j h.1,D.relation_invariant T k true j h.2⟩)
    ho hu
  obtain ⟨y,hy,hm0,_⟩ := hproj x hx
  obtain ⟨a,ha,ka,ba,_,x',hx',hu'⟩ := D.approximate T hm0 hv ho hx hy 0
  obtain ⟨w,hw,_,hm1⟩ := hproj x' hx'
  obtain ⟨b,hb,kb,bb,hl,z,⟨_,hz⟩,ht⟩ := D.approximate T hm1
    (hv.inter (ho.preimage (T.cont a.d))) ho ⟨hx',hu'⟩ hw (a.last+1)
  have hab : D.Compatible a b := ⟨ha,hb,hl,ka.trans kb.symm,by simp [ba,bb]⟩
  exact System.return_abs (a := a.d) (b := b.d) (x := z) ⟨a,b,hab,rfl⟩ h0 hz ht

end Katznelson
end

module

public import NilBohr.HKMKernel
public import NilBohr.FiniteOrder

/-! # Quotients by the top structure group and by compact motions -/

@[expose] public section
namespace NilBohr.HKM

open Set Function FiberRecurrence Face TopologicalSpace Motions

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    {T : X ≃ₜ X} {d : ℕ}

private theorem closed_quotient (T : X ≃ₜ X) (r : Setoid X)
    (hr : IsClosed {z : X × X | r.r z.1 z.2})
    (hi : ∀ x y, r.r x y → ∀ k : ℤ, r.r ((T ^ k) x) ((T ^ k) y)) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y) (π : X → Y), FactorMap T R π ∧
        ∀ x y, π x = π y ↔ r.r x y := by
  let π := Quotient.mk r
  let : MetrizableSpace (Quotient r) := continuous_quotient r hr
  have hp : Topology.IsQuotientMap π := isQuotientMap_quotient_mk'
  let f := fun k : ℤ => Quotient.lift (s := r) (π ∘ (T ^ k : X ≃ₜ X))
    (fun x y he => Quotient.sound (hi x y he k))
  have hf (k : ℤ) : Continuous (f k) :=
    hp.continuous_iff.mpr (hp.continuous.comp (T ^ k).continuous)
  have hf' (k : ℤ) : LeftInverse (f (-k)) (f k) := by
    intro z
    obtain ⟨x,rfl⟩ := hp.surjective z
    change π ((T ^ (-k)) ((T ^ k) x)) = π x
    rw [zpow_zpow_apply, neg_add_cancel]
    rfl
  let R : Quotient r ≃ₜ Quotient r := {
    toFun := f 1
    invFun := f (-1)
    left_inv := hf' 1
    right_inv := by simpa only [RightInverse,neg_neg] using hf' (-1)
    continuous_toFun := hf 1
    continuous_invFun := hf (-1)
  }
  have hmap : FactorMap T R π := by
    refine ⟨hp.continuous,hp.surjective,?_⟩
    intro x
    change π (T x) = π ((T ^ (1 : ℤ)) x)
    rw [zpow_one]
  exact ⟨Quotient r,inferInstance,inferInstance,inferInstance,⟨π (Classical.arbitrary X)⟩,
    R,π,hmap,fun _ _ => Quotient.eq⟩

theorem top_factor (H : FiniteOrder T d) (m : ℕ) (he : m+1=d) (hm : 0 < m) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y) (π : X → Y), TopFactor H R π ∧ FiniteOrder R m := by
  subst d
  obtain ⟨Y,t,c,l,n,R,π,hp,hk⟩ := closed_quotient T (relation T H.minimal (m+1))
    (rel_closed T (m+1)) (fun _ _ h k => Rel.invariant h k)
  exact ⟨Y,t,c,l,n,R,π,⟨hp,hk⟩, hp.minimal H.minimal,
    quotient_order hp H.minimal (fun x y => (hk x y).mpr), hm⟩

theorem fiber_metric (H : FiniteOrder T d) : MetrizableSpace (FiberGroup H) := by
  let x := Classical.arbitrary X
  have hc : Continuous (fun a : FiberGroup H => act a x) :=
    act_cont.comp (continuous_id.prodMk continuous_const)
  exact (hc.isClosedEmbedding (fun _ _ he => act_free he)).isEmbedding.metrizableSpace

theorem quotient_motions (H : FiniteOrder T d) (B : Subgroup (Motions H))
    (hc : IsCompact (B : Set (Motions H))) (ht : ∀ g ∈ B, g * time H = time H * g) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y) (π : X → Y), FactorMap T R π ∧
        ∀ x y, π x = π y ↔ ∃ g ∈ B, g x = y := by
  let r : Setoid X :=
    { r := fun x y => ∃ g ∈ B, g x = y
      iseqv := {
        refl := fun x => ⟨1,B.one_mem,rfl⟩
        symm := by
          rintro _ _ ⟨g,hg,rfl⟩
          exact ⟨g⁻¹,B.inv_mem hg,inv_apply_apply g _⟩
        trans := by
          rintro _ _ _ ⟨g,hg,rfl⟩ ⟨h,hh,rfl⟩
          exact ⟨h*g,B.mul_mem hh hg,rfl⟩
      } }
  refine closed_quotient T r ?_ ?_
  · let F := fun p : Motions H × X => (p.2,p.1 p.2)
    have hF : Continuous F := continuous_snd.prodMk eval_cont
    have he : {z : X × X | r.r z.1 z.2} = F '' ((B : Set (Motions H)) ×ˢ univ) := by
      ext ⟨x,y⟩
      constructor
      · rintro ⟨g,hg,h⟩
        exact ⟨(g,x),⟨hg,trivial⟩,Prod.ext rfl h⟩
      · rintro ⟨⟨g,z⟩,⟨hg,_⟩,he⟩
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
        exact ⟨g,hg,rfl⟩
    rw [he]
    exact ((hc.prod isCompact_univ).image hF).isClosed
  · rintro x _ ⟨g,hg,rfl⟩ k
    have he : Semiconj g T T := fun z => congrArg (fun h : Motions H => h z) (ht g hg)
    exact ⟨g,hg,semiconj_zpow he k x⟩

theorem quotient_vertical (H : FiniteOrder T d) (K : AddSubgroup (FiberGroup H))
    (hc : IsCompact (K : Set (FiberGroup H))) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y) (π : X → Y), FactorMap T R π ∧
        ∀ x y, π x = π y ↔ ∃ a ∈ K, act a x = y := by
  let B : Subgroup (Multiplicative (FiberGroup H)) :=
    { carrier := {a | a.toAdd ∈ K}
      one_mem' := K.zero_mem
      mul_mem' := fun ha hb => K.add_mem ha hb
      inv_mem' := fun ha => K.neg_mem ha }
  have hB : IsCompact (B : Set (Multiplicative (FiberGroup H))) := hc
  have ht : ∀ g ∈ B.map (central H), g * time H = time H * g := by
    rintro _ ⟨a,_,rfl⟩
    exact central_comm _ _
  obtain ⟨Y,t,c,l,n,R,π,hp,hk⟩ := quotient_motions H _ (hB.image (central_cont H)) ht
  refine ⟨Y,t,c,l,n,R,π,hp,?_⟩
  intro x y
  rw [hk]
  constructor
  · rintro ⟨_,⟨a,ha,rfl⟩,h⟩
    exact ⟨a.toAdd,ha,h⟩
  · rintro ⟨a,ha,h⟩
    exact ⟨_,⟨Multiplicative.ofAdd a,ha,rfl⟩,h⟩

end NilBohr.HKM

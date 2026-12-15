module

public import NilBohr.HKMTower
public import NilBohr.HKMLieSubgroup

/-!
# Functoriality of the top structure group

A map of minimal systems induces a continuous homomorphism of the
structure groups at a common order. We prove surjectivity and identify
the kernel in the vertical and horizontal quotient constructions.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function FiberRecurrence Face Topology Filter TopologicalSpace

variable {X Y X' Y' : Type}
    [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
    [TopologicalSpace X'] [CompactSpace X'] [MetrizableSpace X'] [Nonempty X']
    [TopologicalSpace Y'] [CompactSpace Y'] [MetrizableSpace Y'] [Nonempty Y']
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {F : X → Y} {d m : ℕ}

local instance fiberGroup_t2 {H : FiniteOrder T d} : T2Space (FiberGroup H) :=
  inferInstanceAs (T2Space (Vertical H))

omit [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y] in
theorem rel_factor (hf : FactorMap T R F) {x y : X} (h : Face.Rel T d x y) :
    Face.Rel R d (F x) (F y) := by
  have he : F ∘ cut d x y = cut d (F x) (F y) := by
    funext s
    by_cases hs : s = ∅ <;> simp [cut,hs]
  unfold Face.Rel
  exact he ▸ project_cube hf _ h

omit [Nonempty X] [CompactSpace Y] [Nonempty Y] in
theorem factor_order (H : FiniteOrder T d) (hf : FactorMap T R F) : FiniteOrder R d :=
  ⟨hf.minimal H.minimal,quotient_order hf H.minimal
    (fun x y h => congrArg F (H.order x y h)),H.pos⟩

omit [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    [CompactSpace Y] [Nonempty Y] in
theorem descend_motion {H : FiniteOrder T d} {J : FiniteOrder R d} (hf : FactorMap T R F)
    (a : FiberGroup H) (b : FiberGroup J) {x : X}
    (he : act b (F x) = F (act a x)) (z : X) : act b (F z) = F (act a z) := by
  refine minimal_image_subset H.minimal id continuous_id
    {t | act b (F t) = F (act a t)}
    (isClosed_eq (b.toMul.cont.comp hf.cont) (hf.cont.comp a.toMul.cont)) x ?_ z
  intro n
  have h₁ : act b (R^[n] (F x)) = R^[n] (act b (F x)) := b.toMul.equiv.iterate_right n _
  have h₂ : act a (T^[n] x) = T^[n] (act a x) := a.toMul.equiv.iterate_right n _
  change act b (F (T^[n] x)) = F (act a (T^[n] x))
  rw [hf.intertwine.iterate_right,h₁,h₂,hf.intertwine.iterate_right,he]

variable (H : FiniteOrder T d) (J : FiniteOrder R d) (hf : FactorMap T R F)

include hf in
theorem push_exists :
    ∃ p : FiberGroup H →+ FiberGroup J, Continuous p ∧
      ∀ a x, act (p a) (F x) = F (act a x) := by
  let x := Classical.arbitrary X
  let g := fun a : FiberGroup H => Additive.ofMul
    (Vertical.move J (rel_factor hf (a.toMul.same x)))
  have he (a : FiberGroup H) (z : X) : act (g a) (F z) = F (act a z) :=
    descend_motion hf a (g a) (x := x) (Vertical.move_self J _) z
  let p : FiberGroup H →+ FiberGroup J := {
    toFun := g
    map_zero' := act_free (x := F x) (he 0 x)
    map_add' := fun a b => act_free (x := F x) (by rw [act_add,he,he,he,act_add])
  }
  refine ⟨p,?_,he⟩
  apply continuous_of_isClosed_graph
  have hg : (⇑p).graph =
      {v : FiberGroup H × FiberGroup J | act v.2 (F x) = F (act v.1 x)} := by
    ext v
    change p v.1 = v.2 ↔ act v.2 (F x) = F (act v.1 x)
    exact ⟨fun hv => (show p v.1 = v.2 from hv) ▸ he v.1 x,
      fun hv => act_free ((he v.1 x).trans hv.symm)⟩
  rw [hg]
  exact isClosed_eq ((Vertical.eval_cont (F x)).comp continuous_snd)
    (hf.cont.comp ((Vertical.eval_cont x).comp continuous_fst))

omit [CompactSpace Y] [Nonempty Y] in
theorem recover_vertical (K : AddSubgroup (FiberGroup H))
    (hk : ∀ x y, F x = F y ↔ ∃ a ∈ K, act a x = y)
    (x : X) (y : Y) (h : Face.Rel R d y (F x)) (hF : FactorMap T R F) :
    ∃ z, F z = y ∧ Face.Rel T d z x := by
  obtain ⟨v,hv,hproj⟩ := lift_cube hF _ h
  have hshift (s : Vertex d) :
      ∃ a ∈ K, act a (v s) = if s = ∅ then v ∅ else x := by
    by_cases hs : s = ∅
    · exact ⟨0,K.zero_mem,by simp [act_zero,hs]⟩
    · rw [ite_eq_right hs]
      exact (hk _ _).mp (by rw [hproj];simp [cut,hs])
  choose β _ hβ using hshift
  have he : modify β v = cut d (v ∅) x := funext hβ
  exact ⟨v ∅,by rw [hproj];simp [cut],by unfold Face.Rel; exact he ▸ modify_any β hv⟩


include hf in
theorem vertical_character (K : AddSubgroup (FiberGroup H))
    (hk : ∀ x y, F x = F y ↔ ∃ a ∈ K, act a x = y)
    {ι : Type} (χ : FiberGroup H →+ (ι → UnitAddCircle))
    (hc : Continuous χ) (he : χ.ker = K) :
    ∃ ψ : FiberGroup J →+ (ι → UnitAddCircle), Continuous ψ ∧ Injective ψ := by
  obtain ⟨p,hp,hact⟩ := push_exists H J hf
  let x := Classical.arbitrary X
  have hu : Surjective p := by
    intro b
    obtain ⟨z,hz,h⟩ := recover_vertical H K hk x _ (b.toMul.same (F x)) hf
    let a := Additive.ofMul (Vertical.move H h)
    exact ⟨a,act_free ((hact a x).trans ((congrArg F (Vertical.move_self H h)).trans hz))⟩
  have hker : p.ker = χ.ker := by
    rw [he]
    ext a
    constructor
    · intro h
      have ha := hact a x
      rw [show p a = 0 from h,act_zero] at ha
      obtain ⟨b,hb,he⟩ := (hk _ _).mp ha
      exact act_free he ▸ hb
    · intro h
      apply act_free (x := F x)
      rw [hact,act_zero]
      exact ((hk _ _).mpr ⟨a,h,rfl⟩).symm
  let ψ := p.liftOfSurjective hu ⟨χ,le_of_eq hker⟩
  have hψ (a) : ψ (p a) = χ a := p.liftOfRightInverse_comp_apply _
    (rightInverse_surjInv hu) ⟨χ,le_of_eq hker⟩ a
  refine ⟨ψ,?_,?_⟩
  · rw [(hp.isClosedMap.isQuotientMap hp hu).continuous_iff]
    rwa [show ψ ∘ p = χ from funext hψ]
  · intro b c h
    obtain ⟨u,rfl⟩ := hu b
    obtain ⟨v,rfl⟩ := hu c
    rw [hψ,hψ] at h
    have hmem : u-v ∈ χ.ker := by rw [AddMonoidHom.mem_ker,map_sub,h,sub_self]
    rwa [← hker,AddMonoidHom.mem_ker,map_sub,sub_eq_zero] at hmem

theorem transfer_chart {A B ι : Type} [TopologicalSpace A] [AddCommGroup A]
    [TopologicalSpace B] [AddCommGroup B] [CompactSpace A] [T2Space B]
    (L : LocalChart A ι) (p : A →+ B) (hp : Continuous p) (he : Bijective p) :
    Nonempty (LocalChart B ι) := by
  let e : A ≃ₜ B := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective p he) hp
  refine ⟨⟨p.comp L.q,hp.comp L.continuous,L.e.trans e.toOpenPartialHomeomorph,
    ⟨L.source,mem_univ _⟩,?_⟩⟩
  funext x
  exact congrArg p (congrFun L.agree x)

variable {T' : X' ≃ₜ X'} {R' : Y' ≃ₜ Y'} {π : X → Y} {π' : X' → Y'}
    {a : X → X'} {b : Y → Y'}

omit [CompactSpace Y'] [MetrizableSpace Y'] [Nonempty Y'] [CompactSpace Y] [Nonempty Y] [MetrizableSpace Y] in
theorem horizontal_quotient (P : TopFactor H R π) (h : LieFiber H)
    (J' : FiniteOrder R' m) (he : m+1=d) (H' : FiniteOrder T' d)
    (ha : FactorMap T T' a) (_hb : FactorMap R R' b) (hp : FactorMap T' R' π')
    (hs : ∀ x, π' (a x) = b (π x))
    (hi : ∀ x y, π x = π y → a x = a y → x = y)
    (hl : ∀ x y, b (π x) = b (π y) → ∃ z, a z = a x ∧ π z = π y) :
    LieFiber H' ∧ TopFactor H' R' π' := by
  have heq (x y : X') (h : Face.Rel T' d x y) : π' x = π' y :=
    J'.order _ _ (by rw [he];exact rel_factor hp h)
  obtain ⟨p,hp',hact⟩ := push_exists H H' ha
  let x := Classical.arbitrary X
  have hinj : Injective p := by
    intro u v huv
    apply act_free (x := x)
    apply hi
    · rw [P.act_proj,P.act_proj]
    · rw [← hact,← hact,huv]
  have hlift (x y : X) (hx : π' (a x) = π' (a y)) :
      ∃ u : FiberGroup H, a (act u y) = a x := by
    rw [hs,hs] at hx
    obtain ⟨z,hz,hzy⟩ := hl x y hx
    obtain ⟨u,hu⟩ := P.fiber hzy
    exact ⟨u,by rw [hu,hz]⟩
  have hsurj : Surjective p := by
    intro u
    obtain ⟨z,hz⟩ := ha.onto (act u (a x))
    have hh := heq _ _ (u.toMul.same (a x))
    obtain ⟨w,hw⟩ := hlift z x (hz.symm ▸ (show π' (act u (a x)) = π' (a x) from hh))
    exact ⟨w,act_free ((hact w x).trans (hw.trans hz))⟩
  refine ⟨?_,⟨hp,fun z w => ⟨?_,heq _ _⟩⟩⟩
  · obtain ⟨ι,_,⟨L⟩⟩ := h
    exact ⟨ι,inferInstance,transfer_chart L p hp' ⟨hinj,hsurj⟩⟩
  · obtain ⟨x,rfl⟩ := ha.onto z
    obtain ⟨y,rfl⟩ := ha.onto w
    intro hx
    obtain ⟨u,hu⟩ := hlift x y hx
    rw [← hu]
    exact rel_factor ha (u.toMul.same y)


include hf in
theorem vertical_quotient (K : AddSubgroup (FiberGroup H))
    (hk : ∀ x y, F x = F y ↔ ∃ a ∈ K, act a x = y)
    {ι : Type} [Fintype ι] (χ : FiberGroup H →+ (ι → UnitAddCircle))
    (hc : Continuous χ) (he : χ.ker = K) : ∃ J : FiniteOrder R d, LieFiber J := by
  let J := factor_order H hf
  obtain ⟨ψ,hψ,hi⟩ := vertical_character H J hf K hk χ hc he
  exact ⟨J,localChart_of_characters ψ hψ hi⟩

end NilBohr.HKM

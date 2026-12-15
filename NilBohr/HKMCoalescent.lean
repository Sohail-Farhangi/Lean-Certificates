module

public import NilBohr.HKMFinite
public import NilBohr.PolyMaximal
public import NilBohr.NilReturn

/-!
# Coalescence and the meaning of maximality

For a finite-order minimal system, two points identified by an endomorphism
give cubes with a single exceptional vertex in every dimension. The proof
uses gluing, with one layer obtained by applying the endomorphism. Thus
every endomorphism is injective. This also shows why the factorization
in the definition of a maximal pro-nilfactor can be required to commute
with the map from the original system.
-/

@[expose] public section
namespace NilBohr.HKM

open Set Function FiberRecurrence Face TopologicalSpace ProLimits NilSystems

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
    {T : X ≃ₜ X} {R : Y ≃ₜ Y} {f : X → X} {π : X → Y} {d : ℕ}

/-- Duplicate a face cube and apply an endomorphism on one layer. -/
theorem endomorphism_layer (hm : ForwardMinimal T) (hf : FactorMap T T f) {x : X}
    {v : V d X} (hv : v ∈ P T (Fin d) x) : Adjacent T v (f ∘ v) := by
  let g := fun a : V d X => (a,f ∘ a)
  have hc : Continuous g :=
    continuous_id.prodMk (continuous_pi fun i => hf.cont.comp (continuous_apply i))
  refine closure_minimal (t := g ⁻¹' {p : V d X × V d X | Adjacent T p.1 p.2}) ?_
    ((adjacent_closed T).preimage hc) hv
  rintro _ ⟨w,rfl⟩
  apply paired_cubes T hm
  apply subset_closure
  refine ⟨x,f x,w,Prod.ext rfl ?_⟩
  funext s
  exact semiconj_zpow hf.intertwine _ _

theorem endomorphism_rel (hm : ForwardMinimal T) (hd : Distal T)
    (hf : FactorMap T T f) {x y : X} (he : f x = f y) (n : ℕ) : Face.Rel T n x y := by
  induction n with
  | zero =>
    have eq : cut 0 x y = fun _ => x := by
      funext s
      simp [cut,Finset.eq_empty_of_forall_notMem (s := s) fun i => Fin.elim0 i]
    unfold Face.Rel
    rw [eq]
    exact constant_Q _ _
  | succ n ih =>
    have ha := endomorphism_layer hm hf (ih.in_P hm)
    have hc : f ∘ cut n x y = fun _ => f y := by
      funext s
      by_cases hs : s = ∅ <;> simp [cut,hs,he]
    rw [hc] at ha
    have hb : Adjacent T (fun _ : Vertex n => f y) (fun _ => y) := by
      apply paired_cubes T hm
      exact subset_closure ⟨f y,y,0,Prod.ext (face_zero _ _).symm (face_zero _ _).symm⟩
    have hq := (adjacent_iff _ _ _).mp (ha.glue hm hd hb)
    have eq : stack (cut n x y) (fun _ => y) = cut (n+1) x y := by
      apply layers_injective
      rw [layers_stack]
      apply Prod.ext <;> funext s <;> simp [layers,lo,hi,cut]
    rw [eq] at hq
    exact hq

theorem coalescent (h : ∀ x y, Face.Rel T d x y → x = y) (hm : ForwardMinimal T)
    (hf : FactorMap T T f) : Injective f :=
  fun x y he => h x y (endomorphism_rel hm (distal_of_order h) hf he d)

/-- Universality as stated before Theorem 4.3. There is no stipulated
identity between the original projection and the composite. -/
structure UniversalFactor (K : SystemClass) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (T : X ≃ₜ X) (R : Y ≃ₜ Y)
    (π : X → Y) : Prop extends FactorMap T R π where
  pro : IsPro K Y R
  universal : ∀ (Z : Type) [TopologicalSpace Z] [CompactSpace Z] [MetrizableSpace Z]
    (S : Z ≃ₜ Z) (p : X → Z), FactorMap T S p → IsPro K Z S →
      ∃ g : Y → Z, FactorMap R S g

variable [Nonempty X]

omit [CompactSpace Y] [MetrizableSpace Y] in
theorem UniversalFactor.kernel (hf : UniversalFactor IsNil T R π)
    (hm : ForwardMinimal T) {x y : X} (he : π x = π y) :
    RegionallyProximalAllOrders T x y := by
  apply (all_rel_iff hm x y).mp
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨Z,_,_,_,S,p,hp,hs,hker⟩ := finite_order.quotient X T hm (n+1) hn
    obtain ⟨g,hg⟩ := hf.universal Z S p hp hs
    have hc : FactorMap T S (g ∘ π) := ⟨hg.cont.comp hf.cont,hg.onto.comp hf.onto,
      fun z => (congrArg g (hf.intertwine z)).trans (hg.intertwine _)⟩
    have hd := quotient_order hp hm (n := n) (fun a b => (hker a b).mpr)
    obtain ⟨u,hu,hue⟩ := hp.descend hc (fun a b h =>
      hd _ _ (rel_factor hc ((hker a b).mp h)))
    apply (hker _ _).mp
    apply coalescent hd (hp.minimal hm) hu
    exact (congrFun hue x).symm.trans ((congrArg g he).trans (congrFun hue y))

omit [CompactSpace Y] in
theorem universal_iff (hm : ForwardMinimal T) :
    UniversalFactor IsNil T R π ↔ MaximalProFactor IsNil T R π := by
  constructor
  · intro hf
    refine ⟨hf.toFactorMap,hf.pro,?_⟩
    intro Z _ _ _ S p hp hs
    have : Nonempty Z := ⟨p (Classical.arbitrary X)⟩
    apply hf.toFactorMap.descend hp
    intro x y he
    have hsum := ((hf.kernel hm he).facePair hm).finiteSumsTo hm
    exact PolySeparation.eq_of_finite_sums
      (pro_theorem41_iff.mpr Malcev.nil_return Z S hs (hp.minimal hm)) (hsum.factor hp)
  · intro hf
    refine ⟨hf.toFactorMap,hf.pro,?_⟩
    intro Z _ _ _ S p hp hs
    obtain ⟨g,hg,_⟩ := hf.maximal Z S p hp hs
    exact ⟨g,hg⟩

end NilBohr.HKM

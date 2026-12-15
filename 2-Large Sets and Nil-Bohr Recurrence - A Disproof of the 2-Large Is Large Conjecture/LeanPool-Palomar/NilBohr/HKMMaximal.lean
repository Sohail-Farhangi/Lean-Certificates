module

public import NilBohr.HKMFinite
public import NilBohr.PolyMaximal
public import NilBohr.NilReturn
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# The maximal pro-nilfactor as a single inverse limit

The closed relations given by cubes with one exceptional vertex form a
decreasing sequence. Every open set containing their intersection therefore
contains one of them. Pass to the corresponding finite-order quotient,
then retain a prescribed Lie tower factor while shrinking the remaining
fibers. Iterating this for countably many open sets yields a single
sequence of nilsystems which distinguishes all pairs distinguished by
any nilfactor.
-/

@[expose] public section
noncomputable section
namespace NilBohr.HKM

open Set Function TopologicalSpace Face ProLimits NilSystems TestFactor

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    {T : X ≃ₜ X}

private structure LieStage (T : X ≃ₜ X) where
  A : TestFactor IsNil T
  [ne : Nonempty A.stage.X]
  d : ℕ
  H : FiniteOrder A.stage.T d
  tower : LieTower H

private abbrev trivialAction : PUnit.{1} ≃ₜ PUnit.{1} := Homeomorph.refl _

omit [CompactSpace X] [MetrizableSpace X] in
private theorem first (T : X ≃ₜ X) : Nonempty (LieStage T) := by
  have J : FiniteOrder trivialAction 1 := by
    refine ⟨?_,fun _ _ _ => Subsingleton.elim _ _,one_pos⟩
    rintro x U _ ⟨y,hy⟩
    exact ⟨1,one_pos,(Subsingleton.elim y (trivialAction^[1] x)) ▸ hy⟩
  have hj : LieTower J := by
    refine .base ?_ rfl
    let A := FiberGroup J
    let : Subsingleton A := ⟨fun x y => Additive.toMul.injective
      (Vertical.ext (fun z => Subsingleton.elim _ _))⟩
    let : Unique A := uniqueOfSubsingleton 0
    let e := Homeomorph.homeomorphOfUnique (Fin 0 → ℝ) A
    exact ⟨Fin 0,inferInstance,⟨0,continuous_const,e.toOpenPartialHomeomorph,
      mem_univ _,funext fun _ => Subsingleton.elim _ _⟩⟩
  exact ⟨⟨⟨⟨PUnit.{1},trivialAction⟩,hj.isNil,fun _ => PUnit.unit,
    continuous_const,fun _ => ⟨Classical.arbitrary X,Subsingleton.elim _ _⟩,fun _ => rfl⟩,
    1,J,hj⟩⟩

private def pairs (T : X ≃ₜ X) (n : ℕ) : Set (X × X) :=
  {z | Face.Rel T (n+2) z.1 z.2}

omit [Nonempty X] [MetrizableSpace X] in
private theorem choose_order (d : ℕ) (U : Set (X × X)) (hu : IsOpen U)
    (hh : (⋂ n, pairs T n) ⊆ U) : ∃ n, d ≤ n ∧ pairs T n ⊆ U := by
  by_contra! hn
  let A (k : ℕ) := pairs T (d + k) ∩ Uᶜ
  have hc (k : ℕ) : IsClosed (A k) :=
    (rel_closed T (d+k+2)).inter hu.isClosed_compl
  have hne (k : ℕ) : (A k).Nonempty := by
    obtain ⟨z,hz,hz'⟩ := Set.not_subset.mp (hn (d+k) (by omega))
    exact ⟨z,hz,hz'⟩
  have hdown (k : ℕ) : A (k+1) ⊆ A k := fun _ h =>
    ⟨Face.Rel.down h.1 (by omega),h.2⟩
  obtain ⟨z,hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    A hdown hne (hc 0).isCompact hc
  exact (mem_iInter.mp hz 0).2 (hh (mem_iInter.mpr fun n =>
    Face.Rel.down (mem_iInter.mp hz n).1 (by omega)))

private theorem refine_stage (hm : ForwardMinimal T) (B : LieStage T)
    (U : Set (X × X)) (hu : IsOpen U) (hh : (⋂ n, pairs T n) ⊆ U) :
    ∃ C : LieStage T, Refines C.A B.A ∧ ∀ x y, C.A.p x = C.A.p y → (x,y) ∈ U := by
  let : Nonempty B.A.stage.X := B.ne
  obtain ⟨n,hn,hU⟩ := choose_order B.d U hu hh
  obtain ⟨Y,_,_,_,R,π,hf,_,he⟩ := finite_order.quotient X T hm (n+2) (by omega)
  let : Nonempty Y := ⟨π (Classical.arbitrary X)⟩
  have H : FiniteOrder R (n+1) :=
    ⟨hf.minimal hm,quotient_order hf hm (fun x y => (he x y).mpr),by omega⟩
  obtain ⟨p,hp,heq⟩ := hf.descend B.A.map fun x y h =>
    B.H.order _ _ (rel_factor B.A.map (((he x y).mp h).down (by omega)))
  obtain ⟨V,hv,hd,hs⟩ := push_control hf U hu (fun x y h => hU ((he x y).mp h))
  obtain ⟨Z,_,_,_,_,S,q,K,hq,ht,hk⟩ := refine_tower H (n+1) B.H hp B.tower V hv hd
  have hqπ : FactorMap T S (q ∘ π) :=
    ⟨hq.cont.comp hf.cont,hq.onto.comp hf.onto,
      fun x => (congrArg q (hf.intertwine x)).trans (hq.intertwine _)⟩
  have hK := ht.tower le_rfl
  let C : LieStage T := ⟨⟨⟨Z,S⟩,hK.isNil,q ∘ π,hqπ⟩,n+1,K,hK⟩
  refine ⟨C,?_,fun x y h => hs x y (hk _ _ h).2⟩
  intro x y h
  rw [heq]
  exact (hk _ _ h).1

private theorem lie_chain (hm : ForwardMinimal T) :
    ∃ A : ℕ → TestFactor IsNil T, (∀ i, Refines (A (i+1)) (A i)) ∧
      ∀ x y, (∀ n, (A n).p x = (A n).p y) → RegionallyProximalAllOrders T x y := by
  have hg : IsGδ (⋂ n, pairs T n) := IsGδ.iInter fun n => (rel_closed T (n+2)).isGδ
  obtain ⟨U,hu,he⟩ := hg.eq_iInter_nat
  obtain ⟨B⟩ := first T
  choose step hstep using fun (i : ℕ) (D : LieStage T) =>
    refine_stage hm D (U i) (hu i) (by rw [he]; exact iInter_subset _ i)
  let D : ℕ → LieStage T := Nat.rec B step
  refine ⟨fun i => (D i).A,fun i => (hstep i (D i)).1,?_⟩
  intro x y h
  have hxy : (x,y) ∈ ⋂ i, U i :=
    mem_iInter.mpr fun i => (hstep i (D i)).2 _ _ (h (i+1))
  rw [← he] at hxy
  exact (all_rel_iff hm x y).mp fun n _ =>
    Face.Rel.down (mem_iInter.mp hxy n) (by omega)

/-- Every compact metrizable minimal system has a maximal pro-nilfactor
with the full universal property for the given projection. -/
theorem maximal : HasMaximalFactors IsNil := by
  intro Z _ _ _ _ Q hm
  obtain ⟨A,hA,hs⟩ := lie_chain hm
  refine ⟨Image A,inferInstance,inferInstance,inferInstance,action A,project A,
    universal A ?_ (tower A hA)⟩
  exact fun x y h =>
    (PolyFiniteOrder.same_iff_regional Malcev.nil_return finite_order hm).mpr (hs x y h)

/-- On a minimal system, having the arithmetic return property at every
point is equivalent to being a single inverse limit of nilsystems. -/
theorem arithmetic_iff_pro (hm : ForwardMinimal T) :
    ArithmeticSystem X T ↔ IsPro IsNil X T := by
  refine ⟨fun ha => ?_,fun hp => pro_theorem41_iff.mpr Malcev.nil_return X T hp hm⟩
  obtain ⟨A,hA,hs⟩ := lie_chain hm
  obtain ⟨P⟩ := tower A hA
  have ht := projectMap A
  refine ⟨{
    stage := P.stage
    belongs := P.belongs
    bond := P.bond
    bondCont := P.bondCont
    bondOnto := P.bondOnto
    bondComm := P.bondComm
    p := fun i => P.p i ∘ project A
    cont := fun i => (P.cont i).comp ht.cont
    comm := fun i x => (congrArg (P.p i) (ht.intertwine x)).trans (P.comm i _)
    compat := fun i x => P.compat i _
    separate := ?_
    realize := ?_
  }⟩
  · intro x y hxy
    have he : project A x = project A y := P.separate _ _ hxy
    exact PolySeparation.eq_of_regional ha hm (hs x y (fun i => congrFun (congrArg Subtype.val he) i))
  · intro f hf
    obtain ⟨z,hz⟩ := P.realize f hf
    obtain ⟨x,rfl⟩ := ht.onto z
    exact ⟨x,hz⟩

/-- In particular a minimal inverse limit of pro-nilsystems
itself has a one-level presentation. -/
theorem flatten (hm : ForwardMinimal T) :
    IsPro (IsPro IsNil) X T ↔ IsPro IsNil X T :=
  (PolyFiniteOrder.arithmetic_iff Malcev.nil_return finite_order hm).symm.trans
    (arithmetic_iff_pro hm)

end NilBohr.HKM

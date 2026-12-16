module

public import NilBohr.PolySeparation
public import NilBohr.FiniteOrder

/-!
# Arithmetic tests from the structure theorem for systems of finite order

Use the quotients by the relations in consecutive cube dimensions. The
intersection of these relations is diagonal on an arithmetic system.
Consequently the system is the inverse limit of these quotients. If
the structure theorem presents each such quotient as a limit of members
of K, two applications of the cylinder argument suffice to find arithmetic
test sets inside individual members of K. This avoids any geometric
description of a polynomial orbit closure or of a joining.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PolyFiniteOrder

open Set Function TopologicalSpace TopologicalReturnTimes TestFactor
open ProLimits NilSystems SizeSequences

variable {K : SystemClass} {X : Type} [TopologicalSpace X] [CompactSpace X]
  [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X}

/-- The quotient factors are nested and identify precisely the pairs
regionally proximal at every order when taken together. -/
theorem quotients (h : FiniteOrderInput K) (hm : ForwardMinimal T) :
    ∃ A : ℕ → TestFactor (IsPro K) T, (∀ i, Refines (A (i+1)) (A i)) ∧
      ∀ x y, (∀ n, (A n).p x = (A n).p y) ↔ RegionallyProximalAllOrders T x y := by
  have hex (n : ℕ) : ∃ B : TestFactor (IsPro K) T,
      ∀ x y, B.p x = B.p y ↔ Face.Rel T (n+2) x y := by
    obtain ⟨Y,t,c,m,R,π,hf,hY,hker⟩ := h.quotient X T hm (n+2) (by omega)
    exact ⟨⟨{X := Y, T := R},hY,π,hf⟩,hker⟩
  choose A hA using hex
  refine ⟨A,?_,fun x y => ?_⟩
  · intro i x y he
    exact (hA i x y).mpr (((hA (i+1) x y).mp he).down (by omega))
  · rw [← Face.all_rel_iff hm x y]
    constructor
    · intro he n _
      exact ((hA n x y).mp (he n)).down (by omega)
    · intro he n
      exact (hA n x y).mpr (he (n+2) (by omega))

/-- An arithmetic system is an inverse limit of inverse limits of K-systems. -/
theorem arithmetic_pro (h : FiniteOrderInput K) (ha : ArithmeticSystem X T)
    (hm : ForwardMinimal T) : IsPro (IsPro K) X T := by
  obtain ⟨A,hA,hs⟩ := quotients h hm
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
    exact PolySeparation.eq_of_regional ha hm
      ((hs x y).mp (fun i => congrFun (congrArg Subtype.val he) i))
  · intro f hf
    obtain ⟨z,hz⟩ := P.realize f hf
    obtain ⟨x,rfl⟩ := ht.onto z
    exact ⟨x,hz⟩

/-- A point return test in an inverse limit admits a smaller test at one stage. -/
theorem point_descend (h : HasPointModels (IsPro K)) : HasPointModels K := by
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,⟨A⟩,hR,y,U,ho,hy,hs⟩ := h m hm P ε hε
  obtain ⟨i,V,hv,hz,hsub⟩ := A.cylinder y U ho hy
  refine ⟨(A.stage i).X,inferInstance,inferInstance,inferInstance,⟨A.p i y⟩,
    (A.stage i).T,A.belongs i,A.minimal hR i,A.p i y,V,hv,hz,?_⟩
  rintro d ⟨hd,hret⟩
  refine hs ⟨hd,hsub ?_⟩
  rw [mem_preimage,(A.comm i).iterate_right d y]
  exact hret

/-- A multiple return test in an inverse limit can be pushed to one stage
without increasing its length. -/
theorem multiple_descend (h : HasMultipleModels (IsPro K)) : HasMultipleModels K := by
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,⟨A⟩,hR,U,ℓ,ho,⟨y,hy⟩,hℓ,hs⟩ := h m hm P ε hε
  obtain ⟨i,V,hv,hz,hsub⟩ := A.cylinder y U ho hy
  refine ⟨(A.stage i).X,inferInstance,inferInstance,inferInstance,⟨A.p i y⟩,
    (A.stage i).T,A.belongs i,A.minimal hR i,V,ℓ,hv,⟨_,hz⟩,hℓ,?_⟩
  rintro d ⟨hd,z,hret⟩
  obtain ⟨w,rfl⟩ := A.onto i z
  refine hs ⟨hd,w,fun j hj => hsub ?_⟩
  rw [mem_preimage,(A.comm i).iterate_right (j*d) w]
  exact hret j hj

theorem point_models (h : FiniteOrderInput K) : HasPointModels K := by
  apply point_descend
  apply point_descend
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,ha,hR,hmodel⟩ :=
    ReverseModels.point_models arithmetic_orbit_input m hm P ε hε
  exact ⟨Y,t,c,b,n,R,arithmetic_pro h ha hR,hR,hmodel⟩

theorem multiple_models (h : FiniteOrderInput K) : HasMultipleModels K := by
  apply multiple_descend
  apply multiple_descend
  intro m hm P ε hε
  obtain ⟨Y,t,c,b,n,R,ha,hR,hmodel⟩ :=
    ReverseModels.multiple_models arithmetic_orbit_input m hm P ε hε
  exact ⟨Y,t,c,b,n,R,arithmetic_pro h ha hR,hR,hmodel⟩

/-- Proposition 4.2 from Theorem 4.1 and the finite-order structure input. -/
theorem proposition42 (h41 : Theorem41 IsNil) (h : FiniteOrderInput IsNil) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  nil_proposition_4_2 h41 (point_models h) (multiple_models h) S

end NilBohr.PolyFiniteOrder

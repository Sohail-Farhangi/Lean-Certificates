module

public import NilBohr.ArithmeticOrbits
public import NilBohr.V4

/-!
# Separation of minimal arithmetic systems by nilfactors

The Hales-Jewett argument turns finite sums into binary largeness of the
hitting times of any neighborhood of the target. In an arithmetic system,
the coloring theorem then forces the two points to coincide. Thus the
higher regional proximal relation on a minimal arithmetic system is
diagonal. If nilfactors detect non-proximal pairs, they separate all its
points. Only common refinements of pairs of factors on such systems are
needed for the inverse-limit conclusion.
-/

@[expose] public section
noncomputable section

namespace NilBohr.PolySeparation

open Set Function TopologicalSpace TopologicalReturnTimes TestFactor
open ProLimits NilSystems SizeSequences

variable {X : Type} [TopologicalSpace X] {T : X ≃ₜ X} {x y : X}

theorem large_visits (h : FiniteSumsTo T x y) {U : Set X} (ho : IsOpen U) (hy : y ∈ U) :
    TwoLarge (returnTimes T x U) := by
  intro k _ c
  obtain ⟨d,hd,hx,a,hc⟩ := h.colored U ho hy (fun t => c (t+1)) k
  refine ⟨a+1,d,Nat.succ_pos _,hd,⟨hd,hx⟩,?_⟩
  intro j hj
  rw [show a + 1 + j*d = a + j*d + 1 by omega]
  exact hc _ hj.le

theorem eq_of_finite_sums [T2Space X] (ha : ArithmeticSystem X T)
    (h : FiniteSumsTo T x y) : x = y := by
  by_contra hne
  obtain ⟨U,V,ho,hv,hx,hy,hdis⟩ := t2_separation hne
  have hc := mem_closure_of_nilBohrRecurrent_returnTimes T x (ha x) V
    (Theorems.twoLarge_nilBohrRecurrent (large_visits h hv hy))
  obtain ⟨z,hzu,hzv⟩ := mem_closure_iff.mp hc U ho hx
  exact Set.disjoint_left.mp hdis hzu hzv

theorem eq_of_regional [CompactSpace X] [T2Space X] (ha : ArithmeticSystem X T)
    (hm : ForwardMinimal T) (h : RegionallyProximalAllOrders T x y) : x = y :=
  eq_of_finite_sums ha ((h.facePair hm).finiteSumsTo hm)

def Refinable : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
    (T : X ≃ₜ X), ForwardMinimal T → ArithmeticSystem X T →
      ∀ A B : TestFactor IsNil T, ∃ C, Refines C A ∧ Refines C B

theorem refinable_of_common (h : CommonRefinements IsNil) : Refinable :=
  fun X _ _ _ _ T hm _ => (h X T hm).2

variable [CompactSpace X] [MetrizableSpace X] [Nonempty X]

theorem eq_of_same (h : CubeSeparation IsNil)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T) (he : Same IsNil T x y) : x = y :=
  eq_of_finite_sums ha (h X T hm x y he)

/-- A nontrivial arithmetic system already has a nilfactor whenever the
separation implication holds. -/
theorem exists_factor (h : CubeSeparation IsNil)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T) (he : x ≠ y) :
    Nonempty (TestFactor IsNil T) := by
  by_contra hn
  exact he (eq_of_same h ha hm fun A => (hn ⟨A⟩).elim)

/-- The projections of a countable refining family present the original
system as an inverse limit. No class membership of a general joining is
required here. -/
theorem pro_of_separated (h : CubeSeparation IsNil) (href : Refinable)
    (ha : ArithmeticSystem X T) (hm : ForwardMinimal T)
    (hfac : Nonempty (TestFactor IsNil T)) : IsPro IsNil X T := by
  obtain ⟨D⟩ := hfac
  obtain ⟨A,hA,hs⟩ := chain D (href X T hm ha)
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
    exact eq_of_same h ha hm (hs x y (fun i => congrFun (congrArg Subtype.val he) i))
  · intro f hf
    obtain ⟨z,hz⟩ := P.realize f hf
    obtain ⟨x,rfl⟩ := ht.onto z
    exact ⟨x,hz⟩

/-- A nontrivial return test is available from the arithmetic model of
the half-integer frequency. Hence there is at least one minimal nilfactor. -/
theorem nontrivial_model (h : CubeSeparation IsNil) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : MetrizableSpace Y)
      (_ : Nonempty Y) (R : Y ≃ₜ Y), IsNil Y R ∧ ForwardMinimal R := by
  let P : Fin 1 → SpecialGP := fun _ => .atom (1/2) 1 one_pos
  obtain ⟨Y,_,_,_,_,R,ha,hm,u,U,_,hu,hs⟩ :=
    ReverseModels.point_models arithmetic_orbit_input 1 one_pos P (1/2) (by norm_num)
  have hne : u ≠ R u := by
    intro he
    have hv : (1 : ℕ) ∈ returnTimes R u U := ⟨one_pos, by simpa only
      [iterate_one, ← he] using hu⟩
    have hx := (hs hv).2 0
    norm_num [P, SpecialGP.eval, integerDistance, round_eq] at hx
  obtain ⟨A⟩ := exists_factor h ha hm hne
  exact ⟨A.stage.X,inferInstance,inferInstance,inferInstance,⟨A.p u⟩,A.stage.T,
    A.belongs,A.map.minimal hm⟩

variable {S : Set ℕ}

theorem arithmetic_of_point (h : CubeSeparation IsNil) (href : Refinable)
    (hr : Pointwise (IsPro IsNil) S) : NilBohrRecurrent S := by
  apply (arithmetic_pointwise_iff S).mpr
  intro X _ _ _ _ T ha hm x U ho hx
  by_cases he : x = T x
  · obtain ⟨Y,_,_,_,_,R,hR,hmR⟩ := nontrivial_model h
    obtain ⟨d,hd,hpos,_⟩ := hr Y R (isPro_of_mem hR) hmR
      Classical.ofNonempty univ isOpen_univ (mem_univ _)
    have hfix : Function.IsFixedPt T x := he.symm
    exact ⟨d,hd,hpos,by rwa [(hfix.iterate d).eq]⟩
  exact hr X T (pro_of_separated h href ha hm (exists_factor h ha hm he)) hm x U ho hx

theorem arithmetic_of_multiple_returns (h : CubeSeparation IsNil) (href : Refinable)
    (hr : Multiple (IsPro IsNil) S) : NilBohrRecurrent S := by
  apply (arithmetic_multiple_iff S).mpr
  intro X _ _ _ _ T ha hm U ho hne ℓ hℓ
  obtain ⟨x,hx⟩ := hne
  by_cases he : x = T x
  · obtain ⟨Y,_,_,_,_,R,hR,hmR⟩ := nontrivial_model h
    obtain ⟨d,hd,hpos,_⟩ := hr Y R (isPro_of_mem hR) hmR
      univ isOpen_univ univ_nonempty ℓ hℓ
    have hfix : Function.IsFixedPt T x := he.symm
    refine ⟨d,hd,hpos,x,fun j _ => ?_⟩
    rwa [(hfix.iterate (j*d)).eq]
  exact hr X T (pro_of_separated h href ha hm (exists_factor h ha hm he)) hm U ho ⟨x,hx⟩ ℓ hℓ

/-- Proposition 4.2 without the identification of polynomial shift
subsystems as individual Lie nilsystems. -/
theorem proposition42 (hc : Theorem41 IsNil) (h : CubeSeparation IsNil)
    (href : Refinable) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  ⟨⟨theorem41_iff.mp (pro_theorem41_iff.mpr hc) S, arithmetic_of_point h href⟩,
    ⟨fun hr => pro_multiple_of_theorem41 hc (arithmetic_of_point h href hr),
      fun hr => theorem41_iff.mp (pro_theorem41_iff.mpr hc) S
        (arithmetic_of_multiple_returns h href hr)⟩⟩

theorem proposition42_of_structure (hc : CoordinateInput) (h : V4.StructureInput)
    (href : Refinable) (S : Set ℕ) :
    (NilBohrRecurrent S ↔ Pointwise (IsPro IsNil) S) ∧
    (Pointwise (IsPro IsNil) S ↔ Multiple (IsPro IsNil) S) :=
  proposition42 (theorem41_of_coordinates hc) (V4.cubes_of_structure h) href S

end NilBohr.PolySeparation

module

public import NilBohr.PolyFiniteOrder

/-!
# The maximal factor with arithmetic return sets

A canonical quotient by regional proximality of all orders is obtained as
a tower of the finite-order quotients. Its universal property and the
finite-sums description of its fibres follow from the two structural
hypotheses used in Proposition 4.2. This construction retains both levels
of inverse limits, so a separate flattening theorem for nilsystems is
unnecessary.
-/

@[expose] public section
noncomputable section

namespace NilBohr

open Set Function TopologicalSpace TestFactor
open ProLimits NilSystems SizeSequences

variable {K : SystemClass} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {x y : X}

/-- Finite sums witnessing visits survive projection to any factor. -/
theorem FiniteSumsTo.factor (hs : FiniteSumsTo T x y) (hf : FactorMap T R π) :
    FiniteSumsTo R (π x) (π y) := by
  intro U ho hy n
  obtain ⟨w,hw,hw'⟩ := hs (π ⁻¹' U) (ho.preimage hf.cont) hy n
  refine ⟨w,hw,fun I hI => ?_⟩
  rw [← hf.intertwine.iterate_right]
  exact hw' I hI

namespace PolyFiniteOrder

/-- A factor whose system has arithmetic point returns identifies each
pair related by finite-sums visits. -/
theorem same_of_sums (h41 : Theorem41 K) (hm : ForwardMinimal T)
    (hs : FiniteSumsTo T x y) : Same K T x y := by
  intro A
  let : Nonempty A.stage.X := ⟨A.p x⟩
  exact PolySeparation.eq_of_finite_sums (h41 _ _ A.belongs (A.map.minimal hm))
    (hs.factor A.map)

variable [CompactSpace X] [MetrizableSpace X] [Nonempty X]

/-- Equivalence of the geometric and arithmetic return properties, with
two successive limits on the geometric side. -/
theorem arithmetic_iff (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : ArithmeticSystem X T ↔ IsPro (IsPro K) X T :=
  ⟨fun ha => arithmetic_pro h ha hm,
    fun hp => pro_theorem41_iff.mpr (pro_theorem41_iff.mpr h41) X T hp hm⟩

theorem same_iff_regional (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : Same K T x y ↔ RegionallyProximalAllOrders T x y :=
  ⟨h.structureInput X T hm x y,fun hr =>
    same_of_sums h41 hm ((hr.facePair hm).finiteSumsTo hm)⟩

theorem same_iff_sums (h41 : Theorem41 K) (h : FiniteOrderInput K)
    (hm : ForwardMinimal T) : Same K T x y ↔ FiniteSumsTo T x y :=
  ⟨fun he => ((h.structureInput X T hm x y he).facePair hm).finiteSumsTo hm,
    same_of_sums h41 hm⟩

/-- Existence of the maximal factor in the class of two-level limits. -/
theorem maximal (h41 : Theorem41 K) (h : FiniteOrderInput K) : HasMaximalFactors (IsPro K) := by
  intro Z _ _ _ _ Q hm
  obtain ⟨A,hA,hs⟩ := quotients h hm
  refine ⟨Image A,inferInstance,inferInstance,inferInstance,action A,project A,
    universal A ?_ (tower A hA)⟩
  intro u v he
  exact same_of_sums (pro_theorem41_iff.mpr h41) hm
    ((((hs u v).mp he).facePair hm).finiteSumsTo hm)

/-- Any maximal two-level limit factor has exactly the finite-sums
pairs as fibres. -/
theorem kernel (h41 : Theorem41 K) (h : FiniteOrderInput K)
    [CompactSpace Y] [MetrizableSpace Y] (hm : ForwardMinimal T)
    (hf : MaximalProFactor (IsPro K) T R π) :
    π x = π y ↔ FiniteSumsTo T x y := by
  constructor
  · intro he
    apply (same_iff_sums h41 h hm).mp
    intro B
    obtain ⟨g,_,hg⟩ := hf.maximal _ B.stage.T B.p B.map (isPro_of_mem (isPro_of_mem B.belongs))
    rw [hg,comp_apply,comp_apply,he]
  · intro hs
    let : Nonempty Y := ⟨π x⟩
    exact PolySeparation.eq_of_finite_sums
      ((arithmetic_iff h41 h (hf.toFactorMap.minimal hm)).mpr hf.pro)
      (hs.factor hf.toFactorMap)

theorem characteristic (h41 : Theorem41 K) (h : FiniteOrderInput K) :
    Characteristic (IsPro K) := by
  intro Z W _ _ _ _ _ _ _ Q P f hm hf
  exact (fiber_of_sums (T := Q) (π := f) fun _ _ =>
    (kernel h41 h hm hf).mp).linearLifting hm hf.cont hf.onto

end PolyFiniteOrder

end NilBohr

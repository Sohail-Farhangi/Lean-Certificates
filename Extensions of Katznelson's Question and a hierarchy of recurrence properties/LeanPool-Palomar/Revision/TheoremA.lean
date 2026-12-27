module
public import Revision.Observation
public import Revision.FirstRank
public import Revision.Distal
public import Katznelson.NilFrequencies

/-! Theorem A. The order of the existential and universal quantifiers is important here. -/
@[expose] public section
noncomputable section
namespace Katznelson.Revised
open Finset
open scoped Tower.Chain
open Set TopologicalSpace Filter Topology
open MeasureTheory Paper CentralShift NilBohr Drive
open scoped Matrix.Norms.L2Operator Drive

def Strict {X : Type} [TopologicalSpace X] [MeasurableSpace X] (T : X ≃ₜ X) :=
  (∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x))) ∧
  (∃! μ : ProbabilityMeasure X, MeasurePreserving T (μ : Measure X) μ)

def FourOpen {X : Type} [TopologicalSpace X] (T : X ≃ₜ X) (R : Set ℕ) (U : Set X) :=
  IsOpen U ∧ U.Nonempty ∧
  (⋃ i : Fin 4, (T : X → X)^[i.val] ⁻¹' U) = univ ∧ missed T R U

def RankTwoWitness (R : Set ℕ) :=
  ∃ (p : ℕ) (_ : NeZero p), 2 ≤ p ∧
    ∃ (P : Periods) (T : P.Base × Twin p ≃ₜ P.Base × Twin p),
    (∃ A : P.Base → Twin p, Continuous A ∧
      ∀ x g, T (x,g) = (P.shift 1 x,A x * g)) ∧
    Strict T ∧ Distal (action T) ∧ ExactRank 2 (action T) ∧ ∃ U, FourOpen T R U

theorem strict_of_system {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (T : System X) (hm : T.Minimal) (hi : ∃! μ, T.InvariantLaw μ) : Strict (T.homeo 1) := by
  refine ⟨(minimal_iff _).mp ?_,?_⟩
  · rwa [recover]
  simp_rw [← invariant_iff,recover]
  exact hi

theorem open_reversal {X : Type} [TopologicalSpace X] [Nonempty X] {T : System X}
    {R : Set ℕ} (H : Reversal T R) (h₀ : 0 ∉ R) : ∃ U, FourOpen (T.homeo 1) R U := by
  let U := {x | 1/3 < H.g x}
  let x := Classical.arbitrary X
  obtain ⟨i,hi⟩ := H.covers x
  refine ⟨U,isOpen_lt continuous_const H.continuous,⟨_,hi⟩,?_,?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun y => ?_
    obtain ⟨j,hj⟩ := H.covers y
    exact mem_iUnion.mpr ⟨j,by rw [Set.mem_preimage,← at_nat,recover]; exact hj⟩
  rw [← omitted h₀,recover]
  exact H.forbids (by norm_num : (1:ℝ)/5 < 1/3)

theorem rank_two {p : ℕ} [NeZero p] (hp : 2 ≤ p) (C : Scheme (Twin p))
    (H : Reversal C.system C.chosen) : RankTwoWitness C.chosen := by
  obtain ⟨U,hU⟩ := open_reversal H C.away
  refine ⟨p,‹_›,hp,C.P,C.system.homeo 1,⟨C.limit 1,C.cont 1,fun _ _ => rfl⟩,
    strict_of_system _ C.minimal C.unique,?_,?_,U,hU⟩
  · rw [recover]
    exact rank_distal C.step_two
  rw [recover]
  refine ⟨C.step_two,fun _ hr => ?_⟩
  have hh := bohr_rank_one C.bohr C.minimal hr U hU.1 hU.2.1
  have hn := (omitted C.away).mpr hU.2.2.2
  rw [recover] at hn
  exact hn hh

/-- Theorem A, with the uniform frequency consequence from Corollary 13.1. -/
theorem theoremA :
    ∃ (R : Set ℕ) (Y : Binary), 0 ∉ R ∧ (∀ r ∈ R, 4 ∣ r) ∧ Bohr R ∧
      NilReturns R ∧ NilBohrRecurrent R ∧ RankTwoWitness R ∧
      IsClopen Y.one ∧ Strict (shift Y) ∧ FourOpen (shift Y) R Y.one ∧
      ChromaticNumber R 4 ∧ shared Y ∧
      ∀ x : Y.states, UniformWord x.val ∧ GapFour (Ones x.val) ∧
        ∀ r ∈ R, (r : ℤ) ∉ Diff (Ones x.val) := by
  obtain ⟨p,hp,hq,C,⟨H⟩⟩ := reversal_exists
  obtain ⟨Y,h⟩ := H.binary C.minimal C.unique C.away C.divides C.bohr
  have hfour := h.exactly_four
  obtain ⟨h₀,hd,hb,hu,hf,ha⟩ := h
  exact ⟨C.chosen,Y,h₀,hd,hb,nil_geometric C.nil,C.nil,rank_two hq C H,Y.clopen,
    ⟨dense_orbits Y,unique hu⟩,⟨Y.clopen.isOpen,ha.1,covers hf,misses h₀ ha⟩,
    hfour,uniform_over_subshift hu,fun x =>
    ⟨Y.uniform_word x,Y.gap x hf,fun _ hr => Y.avoid_diff x ha hr
      (Nat.pos_of_ne_zero (fun e => h₀ (e ▸ hr)))⟩⟩

end Katznelson.Revised
end

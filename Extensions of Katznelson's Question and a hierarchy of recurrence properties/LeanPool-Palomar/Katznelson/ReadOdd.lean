module
public import Katznelson.ReadPoint

/-! Section 14: the alternating two-cycle witnesses nonrecurrence of the odd positive integers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Reading
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped ENNReal

def odds : Set ℕ := {n | n % 2 = 1}
def alternating : System Bool where
  run i b := if i%2 = 0 then b else !b
  zero := by simp
  add i j b := by
    split_ifs <;> first | rfl | omega | simp
  cont _ := continuous_of_discreteTopology

theorem alt_minimal : alternating.Minimal := by
  intro x U _ h
  obtain ⟨y,hy⟩ := h
  cases x <;> cases y
  · exact ⟨0,hy⟩
  · exact ⟨1,hy⟩
  · exact ⟨1,hy⟩
  · exact ⟨0,hy⟩

theorem alt_no : ¬ alternating.Returns odds {true} := by
  rintro ⟨n,h,_,x,hx,he⟩
  change n%2 = 1 at h
  have e : (n:ℤ)%2 ≠ 0 := by omega
  change x = true at hx
  change (if (n:ℤ)%2 = 0 then x else !x) = true at he
  rw [ite_eq_right e,hx] at he
  contradiction

theorem finite_unique {A : Type} [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A]
    (T : System A) (h : T.Minimal) {μ ν : ProbabilityMeasure A}
    (hm : T.ErgodicLaw μ) (hn : T.InvariantLaw ν) : ν = μ := by
  apply hm.eq_of_ac hn
  intro s hs
  by_cases he : s = ∅
  · simp [he]
  have eq : (⋃ j, T j ⁻¹' s) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr
      (h x s (isOpen_discrete _) (nonempty_iff_ne_empty.mpr he))
  have hh : (μ : Measure A) (⋃ j, T j ⁻¹' s) = 0 :=
    measure_iUnion_null (fun j => ((hm.1 j).measure_preimage
      (isOpen_discrete s).measurableSet.nullMeasurableSet).trans hs)
  simp [eq] at hh

theorem odd_profile (S : Set Profile) (hne : S.Nonempty) (hs : S.Subsingleton) :
    Prescribes odds S := by
  obtain ⟨Y,he,⟨π⟩⟩ := binary_factor alt_minimal
    ⟨isClosed_discrete _,isOpen_discrete _⟩ (singleton_nonempty _) alt_no
  refine ⟨by simp [odds],?_,Y,he,?_⟩
  · intro X τ c m a b ne T _ _
    obtain ⟨μ,hμ⟩ := T.ergodic_exists
    exact ⟨⟨fun _ => ⟨μ,hμ⟩,fun x y _ => Subtype.ext (hs x.property y.property)⟩⟩
  obtain ⟨p,hp⟩ := hne
  obtain ⟨μ,hμ⟩ := alternating.ergodic_exists
  refine ⟨{
    toFun := fun _ => ⟨_,π.ergodic hμ⟩
    invFun := fun _ => ⟨p,hp⟩
    left_inv := fun q => Subtype.ext (hs hp q.property)
    right_inv := ?_
    continuous_toFun := continuous_const
    continuous_invFun := continuous_const }⟩
  intro ν
  obtain ⟨ρ,hρ,hν⟩ := π.lift_invariant (ν:=ν.val) ν.property.1
  rw [finite_unique _ alt_minimal hμ hρ] at hν
  exact Subtype.ext hν

end Katznelson.Reading
end

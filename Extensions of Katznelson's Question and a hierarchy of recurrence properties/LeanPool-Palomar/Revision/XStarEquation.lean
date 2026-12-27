module
public import Revision.XStarWindow
public import Revision.XStarGap
public import Revision.PaperRank

/-! Equation (14.1) works with the original constants and the prescribed ball, in all the clauses of Theorem B. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Star
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open Hull Hull.Motion CentralShift DualGraph Drive Lifting
open scoped Matrix.Norms.L2Operator Tower.Chain
variable {n : ℕ}

theorem ball_open (i : Fin n) :
    IsOpen (ball i) ∧ (ball i).Nonempty := by
  refine ⟨isOpen_lt ((read_cont i).sub continuous_const).norm continuous_const, (0,1), ?_⟩
  change ‖(1 : Mat 2)-1‖ < 1/4
  norm_num

theorem no_hit (i : Fin n) (g : Motion (X n)) :
    Paper.missed g.home (times i g) (ball i) := by
  intro t ht
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hx'⟩
  change g.home^[t] x ∈ ball i at hx'
  rw [← Paper.at_nat] at hx'
  change Run g t x ∈ ball i at hx'
  rw [run_nat] at hx'
  exact (by norm_num : ¬ (3:ℝ)/2 < 1/2)
    ((gap _ _ hx hx').trans ((sup_test _ _).mp ht.2 x))

theorem equation14_1 (hn : 0 < n) :
    ∃ (i : Fin n) (g : Motion (X n)), i.val+1 = n ∧
      0 ∉ times i g ∧ IsOpen (ball i) ∧ (ball i).Nonempty ∧
      Paper.missed g.home (times i g) (ball i) ∧
      Revised.Strict g.home ∧ Distal (Run g) ∧ ExactRank (n+1) (Run g) ∧
      CompactSharp n g ∧
      (∀ Y, Mixture (FiniteRank n) Y → AdmissibleReturns (times i g) Y) ∧
      (∀ {Y : Type} [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y]
        (T : System Y), T.Minimal → RankLE n T → OpenReturns (times i g) T) := by
  obtain ⟨c,hc,_⟩ := section15_with_shape n
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by change n-1+1 = n; omega
  let R := times i c.1
  have h : Captures R c.1 (c.2 (i,token)) := by
    rw [loaded_flip hc hi]
    exact captures i c.1
  have ht : TopTests n R := by
    intro Y τ _ _ S hs
    let _ := metrizableSpaceMetric Y
    exact link_returns (hc.rank_link hn hs i hi.ge token) h
  obtain ⟨ho,hu⟩ := ball_open i
  have hm : ¬ (Run c.1).Recurrent R := by
    intro hh
    obtain ⟨l,hl,_,hne⟩ := (Paper.returns_iff _ _ _).mp (hh _ ho hu)
    exact hne.ne_empty (no_hit i c.1 _ hl)
  have hp : ∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y := by
    intro Y
    apply component_transfer
    rintro Z ⟨m,hm,he⟩
    exact admissible_of_good h (hc.skew_good he i (by omega) _)
  have hr : ExactRank (n+1) (Run c.1) :=
    ⟨hc.rank_bound,fun _ he => hm (ht.recurrent he)⟩
  refine ⟨i,c.1,hi,fun h => (lt_irrefl 0) h.1,ho,hu,no_hit _ _,hc.strict,rank_distal hr.1,
    hr,?_,fun Y hy => hp Y (hy.components.mono fun _ e => e.skew),fun _ => finite_open hp⟩
  obtain ⟨ν,he⟩ := (Run c.1).ergodic_exists
  have hmin := (Paper.minimal_iff _).mpr hc.strict.1
  exact ⟨ν,he,compact_height hr.1 hmin he,fun hx => hm (open_of_returns hmin (hp _ hx))⟩

end Katznelson.Stack.Star
end

module
public import Revision.RHeight
public import Revision.TheoremB

/-! Theorem B including both sharp ranks, allowing arbitrary compact skew covers at each step. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain



open Lifting Expressions
section
variable {n : ℕ} {c : State n}
namespace Loaded
variable (H : Loaded c)
include H

theorem skew_good {Y : Process} {m : ℕ} (hY : SkewHeight m Y) (i : Fin n)
    (hi : m ≤ i.val+1) (d : Token) : Lifting.Good c.1 Y (c.2 (i,d)) := by
  induction m generalizing i d Y with
  | zero => exact point_good hY (base_placement H i d)
  | succ m ih =>
    obtain ⟨Z,hZ,hz,hs⟩ := hY
    by_cases hm : m = 0
    · subst m; exact hs.first hZ (base_placement H i d)
    let j : Fin n := ⟨m-1,by omega⟩
    have hj : j < i := show m-1 < i.val from by omega
    apply skew16_2_graph hs hz _ (H.pairs hj d)
    intro b
    exact ih hZ j (by change m ≤ m-1+1; omega) b.toAdd

theorem skew_tests {Y : Process} (hY : SkewRank n Y) (i : Fin n) (hi : i.val+1 = n) :
    Lifting.Good c.1 Y (c.2 (i,stop)) := by
  obtain ⟨m,hm,he⟩ := hY
  exact H.skew_good he i (by omega) _
end Loaded


end
section
open Lifting MeasureTheory
variable {n : ℕ} {g : Motion (X n)} {d : Base} {R : Set ℕ}

def SkewSharp (n : ℕ) (g : Motion (X n)) :=
  ∃ (ν : ProbabilityMeasure (X n)) (he : (Run g).ErgodicLaw ν),
    SkewHeight (n+1) (measured he.1) ∧ ¬ ByComponents (SkewRank n) (measured he.1)

theorem skew_sharp (h : Tri g d) (hs : Revised.Strict g.home)
    (hp : ∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y)
    (hm : ¬ (Run g).Recurrent R) : SkewSharp n g := by
  have hi := hs.2
  simp_rw [← Paper.invariant_iff] at hi
  obtain ⟨ν,he⟩ := (Run g).ergodic_exists
  exact ⟨ν,he,(triangular_height h hi he).skew,fun hh =>
    hm (open_of_returns ((Paper.minimal_iff _).mpr hs.1) (hp _ hh))⟩


end
open Lifting

theorem skew_theoremB {n : ℕ} (hn : 0 < n) :
    ∃ (R : Set ℕ) (g : Motion (X n)), 0 ∉ R ∧ TopTests n R ∧
      (∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y) ∧
      Revised.Strict g.home ∧ ExactRank (n+1) (Run g) ∧ ¬ (Run g).Recurrent R ∧
      SkewSharp n g := by
  obtain ⟨c,hc,hg⟩ := section15_with_shape n
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by change n-1+1 = n; omega
  obtain ⟨U,ho,hu,V,hv,he⟩ := hc.top hi
  let R := {m : ℕ | 0 < m ∧ c.1^m ∈ V}
  have h : Captures R c.1 (c.2 (i,stop)) := ⟨V,hv,fun _ hm h => ⟨hm,h⟩⟩
  have ht : TopTests n R := by
    intro Y τ _ _ S hs
    let _ := metrizableSpaceMetric Y
    exact link_returns (hc.rank_link hn hs i hi.ge stop) h
  have hm : ¬ (Run c.1).Recurrent R := by
    intro hh
    obtain ⟨l,hl,_,x,hx,hx'⟩ := hh U ho hu
    rw [run_nat] at hx'
    exact he _ hl.2 x hx hx'
  have hp : ∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R Y :=
    fun _ => component_transfer (fun _ hy => admissible_of_good h (hc.skew_tests hy i hi))
  exact ⟨R,c.1,fun h => (lt_irrefl 0) h.1,ht,hp,hc.strict,
    ⟨hc.rank_bound,fun _ hr => hm (ht.recurrent hr)⟩,hm,skew_sharp hg hc.strict hp hm⟩

end Katznelson.Stack
end

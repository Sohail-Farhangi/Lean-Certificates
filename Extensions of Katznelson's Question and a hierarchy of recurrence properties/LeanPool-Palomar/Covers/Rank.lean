module
public import Covers.Trial
public import Covers.Select
public import Revision.PaperRank

/-! The times (14.1) in the new version, with a four-translate witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack.Clock
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain

variable {n : ℕ}

open ShortCover Lifting MeasureTheory Revised Paper

def times (i : Fin n) (M : Margin) (W : Wave M) (g : Motion (X n)) :=
  {t : ℕ | 0 < t ∧ ∀ x, dist (obs i M W ((g^t).home x)) (R^5 * obs i M W x) < M.δ}

theorem construction (i : Fin n) (hi : i.val+1 = n) (M : Margin) (W : Wave M) :
    ∃ c : State n, Loaded c ∧ Captures (times i M W c.1) c.1 (c.2 (i,mark W.p 5)) ∧
      ∃ U, FourOpen c.1.home (times i M W c.1) U := by
  obtain ⟨ψ,hψ,h⟩ := trial_point i M W
  obtain ⟨c,hc,he,hs⟩ := select hi (mark W.p 5) hψ h
  refine ⟨c,hc,?_,_,lemma14_1 M (obs_cont i M W) hs ?_⟩
  · rw [he]
    exact ⟨_,close i M W 5 _ (target i M W),fun _ ht hh => ⟨ht,hh⟩⟩
  intro t ht x
  rw [to_pow]
  exact ht.2 x

def CoveredRank (n : ℕ) (D : Set ℕ) : Prop :=
  ∃ (X : Type) (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MetrizableSpace X)
    (_ : MeasurableSpace X) (_ : BorelSpace X)
    (T : X ≃ₜ X) (U : Set X) (μ : ProbabilityMeasure X)
    (he : (action T).ErgodicLaw μ),
    Strict T ∧ Distal (action T) ∧ ExactRank (n+1) (action T) ∧
      FourOpen T D U ∧ Ergodic T (μ:Measure X) ∧
      CompactHeight (n+1) (measured he.1) ∧ ¬ Mixture (FiniteRank n) (measured he.1)

theorem paperB {n : ℕ} (hn : 0 < n) :
    ∃ D : Set ℕ, 0 ∉ D ∧
      (∀ Y, Mixture (FiniteRank n) Y → AdmissibleReturns D Y) ∧
      (∀ {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
        (T : System X), T.Minimal → RankLE n T → OpenReturns D T) ∧
      CoveredRank n D := by
  obtain ⟨M⟩ := margin
  obtain ⟨W⟩ := DualGraph.source (1/((20:ℕ):ℝ)) 5 M.dpos
  let i : Fin n := ⟨n-1,by omega⟩
  have hi : i.val+1 = n := by change n-1+1 = n; omega
  obtain ⟨c,hc,h,U,hU⟩ := construction i hi M W
  let R' := times i M W c.1
  have ht : TopTests n R' := by
    intro Y τ _ _ S hs
    let _ := metrizableSpaceMetric Y
    exact link_returns (hc.rank_link hn hs i hi.ge _) h
  obtain ⟨ho,hu,hcover,hmiss⟩ := hU
  have hm : ¬ (Run c.1).Recurrent R' := by
    intro hh
    obtain ⟨l,hl,_,hne⟩ := (Paper.returns_iff _ _ _).mp (hh _ ho hu)
    exact hne.ne_empty (hmiss _ hl)
  have hp : ∀ Y, ByComponents (SkewRank n) Y → AdmissibleReturns R' Y := by
    intro Y
    apply component_transfer
    rintro Z ⟨m,hm,he⟩
    exact admissible_of_good h (hc.skew_good he i (by omega) _)
  have hr : ExactRank (n+1) (Run c.1) :=
    ⟨hc.rank_bound,fun _ he => hm (ht.recurrent he)⟩
  obtain ⟨ν,he⟩ := (Run c.1).ergodic_exists
  have hmin := (Paper.minimal_iff _).mpr hc.strict.1
  exact ⟨R',fun hh => (lt_irrefl 0) hh.1,
    fun Y hy => hp Y (hy.components.mono fun _ e => e.skew),fun _ => finite_open hp,
    X n,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    c.1.home,U,ν,he,hc.strict,rank_distal hr.1,hr,⟨ho,hu,hcover,hmiss⟩,
    (Paper.ergodic_iff _ _).mp he,compact_height hr.1 hmin he,fun hx =>
    hm (open_of_returns hmin (hp _ (hx.components.mono fun _ e => e.skew)))⟩

end Katznelson.Stack.Clock
end

module
public import Covers.Directed

/-! Identification from a common limit and directed crossing. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Function MeasureTheory Filter Topology Set TopologicalSpace
open scoped ENNReal

variable {D : ℕ → Archive} {L : ℕ → ℕ} {R : Set ℕ}
    {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetrizableSpace X] [CompactSpace X] {T : System X}

theorem Directed.cannot (d : Directed D R) (hm : T.Minimal) (hbad : ¬ T.Recurrent R)
    {p q : Profile} {μ : ProbabilityMeasure X} (hp : Good D T L p μ) (hq : Good D T L q μ)
    {k : ℕ} (a : p k = false) (b : q k = true) : False := by
  obtain ⟨φ,hφ,hk,ν,hv⟩ := graph_cluster d.repeatQ T μ L k
  have ones : ∀ᵐ z ∂(ν : Measure (X × X)), ∀ u, z ∈ (D u).relation T k true := by
    apply ae_all_iff.mpr
    intro u
    rw [← b]
    exact hq u k φ hφ (by rw [d.same u]; exact hk) ν hv
  obtain ⟨z,hz,hz'⟩ := ((hp 0 k φ hφ hk ν hv).and ones).exists
  rw [a] at hz
  exact disjoint_left.mp (d.cross hm hbad k) hz (mem_iInter.mpr hz')

theorem Directed.unique (d : Directed D R) (hm : T.Minimal) (hbad : ¬ T.Recurrent R)
    {p q : Profile} {μ : ProbabilityMeasure X} (hp : Good D T L p μ)
    (hq : Good D T L q μ) : p = q := by
  funext k
  cases h : p k <;> cases h' : q k
  · rfl
  · exact (d.cannot hm hbad hp hq h h').elim
  · exact (d.cannot hm hbad hq hp h' h).elim
  · rfl

theorem Directed.cardinal [Nonempty X] {P : Set Profile} (d : Directed D R)
    (hm : T.Minimal) (hbad : ¬ T.Recurrent R)
    {η : ℕ → ℝ≥0∞} (hη : ∑' i, η i ≠ ∞)
    (h : ∀ p ∈ P, Available D L η p) :
    Nonempty (P ↪ T.Boundary) := by
  choose f hf hc using fun p : P => (h p.val p.property).force hη T
  refine ⟨⟨fun p => ⟨f p,hf p⟩,?_⟩⟩
  intro p q he
  have he' : f p = f q := congrArg Subtype.val he
  have hs := hc p
  rw [he'] at hs
  exact Subtype.ext (d.unique hm hbad hs (hc q))

end Katznelson.Eleven
end

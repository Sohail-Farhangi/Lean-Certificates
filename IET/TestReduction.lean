module
public import IET.TestProducts
public import IET.LocalConclusion

/-! # Every putative counterexample yields a measurable expanding line

The remaining obstruction is phrased on the same marked tower as the actual
dynamical process. In particular the lattice along the path is not treated
as globally fixed by the field substitutions.
-/

@[expose] public section
noncomputable section
namespace IET
open MeasureTheory Filter Mixing Extraction Chart Chart.Dynamics QuotientLine
open scoped Classical
universe u

namespace Chart.Dynamics.Mark

structure Expansion {T : ℝ → ℝ} {ι : Type} [Fintype ι] {σ : Measure Frequency}
    {m c : ℝ} {N k a t : ℕ} (M : Mark T ι σ m c N k a t)
    (μ : Measure (X T ι σ m c N)) : Prop where
  ready : ∀ᵐ x ∂μ, M.Ready x
  escaping : Escaping μ shift (algebraMap (Polys k) (Scalars k)) M.fieldStep (growth k)
  line : ∃ U ℓ, Line μ shift (rational (X T ι σ m c N) (Clock.Lattice k) (Scalars k))
    (motion M.α M.β) U ℓ (growth k)

end Chart.Dynamics.Mark

theorem statementA_of_noExpansion
    (obstruction : ∀ {T : ℝ → ℝ} {ι : Type} [Fintype ι] [Nonempty ι] {σ : Measure Frequency}
      {m c : ℝ} [Fact (0 < c)] {N k a t : ℕ} (M : Mark T ι σ m c N k a t)
      {μ : Measure (X T ι σ m c N)} [IsProbabilityMeasure μ],
      Ergodic shift μ → ¬ M.Expansion μ) : StatementA.{u} := by
  apply statementA_iff_noLive.mpr
  rintro ⟨T,ht,ho,f,hl⟩
  obtain ⟨g,hg,hn⟩ := hl.unit
  obtain ⟨ι,hι,L,r,h⟩ := minimal ht ho hg
  have htwo := h.two hg
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨m,c,N,_,hc,_,μ,hμ,hp⟩ := ergodic_paths hg hn h
  have : Fact (0 < c) := ⟨hc⟩
  let _ : MeasurableSpace Circle := borel Circle
  have : BorelSpace Circle := ⟨rfl⟩
  have : IsProbabilityMeasure (vectorLaw ht g) := Clock.vector_probability ht.unitary g hn
  have hd := Clock.vector_rajchman ht.unitary g (by rw [ht.unitary_eq]; exact hg.decay)
  obtain ⟨k,a,t,M,D,hD,hr,hb,⟨P⟩⟩ := pairing_exists ho hg hn htwo hμ
  exact obstruction M hμ ⟨hr,M.escaping μ hb,P.line hμ.toMeasurePreserving hd hD hr hb⟩

end IET
end

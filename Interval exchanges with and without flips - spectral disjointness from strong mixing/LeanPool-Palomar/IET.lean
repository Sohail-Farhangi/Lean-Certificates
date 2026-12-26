module
public import IET.TestReduction
public import IET.ExtractionModuloClock
public import IET.SplitFinal
public import IET.PaperVectors

/-! # Interval exchanges with and without flips: Theorem A

Positive autocorrelation limsup, absence of weak decay, and disjointness
from Rajchman measures. No ergodicity assumption on the interval map.
-/

@[expose] public section
namespace IET
open MeasureTheory Filter Mixing Chart Chart.Dynamics Extraction Prefix QuotientLine
open scoped Classical
universe u

theorem theoremA : StatementA.{u} := by
  apply statementA_of_noExpansion
  intro T ι inst hi σ m c hc N k a t M μ hp hμ he
  obtain ⟨U,ℓ,h⟩ := he.line
  let : CharZero (Scalars k) := charZero_of_injective_ringHom
    ((algebraMap (Polys k) (Scalars k)).comp (algebraMap ℂ (Polys k))).injective
  have rule := Split.section_rule μ shift (rational _ (Clock.Lattice k) (QuotientLine.Scalars k))
    M.fieldStep rational_glues
  apply clock_obstruction hμ rule h he.escaping upper lower M.gains M.measurable_rows
  · filter_upwards [he.ready] with x hx
    exact ⟨upper_order x, lower_order x, hx.nontrivial⟩
  · filter_upwards [he.ready] with x hx n _
    exact ⟨towerWords (words x) n, (tower x).moves n, hx.compatible n, hx.coeff n,
      hx.direct n, hx.dual n⟩

end IET

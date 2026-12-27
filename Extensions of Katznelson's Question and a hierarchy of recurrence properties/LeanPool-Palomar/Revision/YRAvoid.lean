module
public import Revision.YRPower

/-! Exact avoidance forces the two marked coordinate spaces to have zero pairing on the indicator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

def mark {A : Set Z.Y} (ha : Z.Pos A) : Signal Z :=
  ⟨A.indicator (fun _ => 1),measurable_const.indicator ha.1,1,
    fun y => by by_cases hy : y ∈ A <;> simp [hy]⟩

theorem cyl (J : Law Z) (p : Poly) (f : Signal Z) :
    (J.cyl [(p,f)]).vec = J.copy p f.vec := by
  apply Lp.ext
  apply (J.cyl_ae _).trans
  apply EventuallyEq.trans _ (J.copy_ae _ _).symm
  filter_upwards [(J.coord p).quasiMeasurePreserving.ae f.ae] with z hz
  simpa [Joining.read] using hz.symm

theorem avoid (h : Moments J) {A : Set Z.Y} (ha : Z.Pos A) {q : Poly}
    (hn : ∀ n, ∀ x ∈ A, Z.R (q.eval n) x ∉ A) :
    ⟪J.copy q (mark ha).vec,J.copy 0 (mark ha).vec⟫ = 0 := by
  rw [← cyl,← cyl]
  have ht := J.ip_limit h [(q,mark ha)] [(0,mark ha)]
  have he (n : ℤ) : ⟪Word.x [(q,mark ha)] n,Word.x [(0,mark ha)] n⟫ = 0 := by
    rw [Word.x,Word.x,Signal.inner_vec]
    apply integral_eq_zero_of_ae
    apply ae_of_all
    intro y
    by_cases hy : y ∈ A
    · simp [Word.raw,Signal.pair,Signal.turn,Signal.const,Z.zero,mark,hy,hn n y hy]
    · simp [Word.raw,Signal.pair,Signal.turn,Signal.const,Z.zero,mark,hy]
  simp_rw [he,Weight.avg_const] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds


end Katznelson.Lifting.Averaging.RationalPart
end

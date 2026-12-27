module
public import Revision.YRPower

/-! Passing equalities of arbitrary square-integrable shifted observables to the law, using countably many bounded truncations. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.RationalPart
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Joining ZeroMean.Realized
variable {Z : Process} {J : Law Z}

theorem copies (h : Moments J) {p q : Poly} {f g : Space Z}
    (hp : ∀ n, (power Z).A (p.eval n) f = (power Z).A (q.eval n) g) :
    J.copy p f = J.copy q g := by
  classical
  let clip (m : ℕ) (x : Space Z) : Signal Z := {
    val := {z | ‖x z‖ ≤ m}.indicator (fun z => x z)
    meas := (Lp.stronglyMeasurable x).measurable.indicator
      (measurableSet_le (Lp.stronglyMeasurable x).measurable.norm measurable_const)
    bound := ⟨m,fun y => by simp only [Set.indicator,Set.mem_ofPred_eq]; split <;> simp_all⟩ }
  have he (m : ℕ) : ∀ᵐ z ∂J.seq.μ, clip m f (z p) = clip m g (z q) := by
    have hh : ∀ n, Word.x [(p,clip m f)] n = Word.x [(q,clip m g)] n := by
      intro n
      apply Lp.ext
      refine (Signal.ae _).trans (EventuallyEq.trans ?_ (Signal.ae _).symm)
      have hf := power_ae f (p.eval n)
      rw [hp n] at hf
      filter_upwards [hf.symm.trans (power_ae g _)] with y hy
      simp only [comp_apply] at hy
      simp [Word.raw,Signal.const,Signal.turn,Signal.pair,clip,Set.indicator,hy]
    simpa only [EventuallyEq,Joining.read,mul_one] using! J.equal_reads h hh
  apply Lp.ext
  apply (J.copy_ae _ _).trans
  refine EventuallyEq.trans ?_ (J.copy_ae _ _).symm
  filter_upwards [ae_all_iff.mpr he] with z hz
  obtain ⟨m,hm⟩ := exists_nat_gt (max ‖f (z p)‖ ‖g (z q)‖)
  simpa only [clip,Set.indicator,Set.mem_ofPred_eq,le_of_max_le_left hm.le,
    le_of_max_le_right hm.le,ite_true] using hz m


end Katznelson.Lifting.Averaging.RationalPart
end

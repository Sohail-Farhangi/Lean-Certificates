module
public import Revision.ZMJDrift
public import Revision.YQPort

/-! Each degree-zero stabilizer acts at the designated coordinate by an ordinary time shift. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
open Polynomial Degree Clock Joining
open Fibres
variable {Z : Process} {J : Law Z}
theorem eval_shift (h : Moments J) (st : Stable J) (p u : Poly) (t : ℤ)
    (hp : (u+taylor t p-p).natDegree ≤ 0) :
    ∃ j : ℤ, ∀ x, st.aff u t (B.pull (J.coord p) x) =
      B.pull (J.coord p) (B.pull (Z.mp j) x) := by
  let j := (u+taylor t p-p).coeff 0
  have hh : u+taylor t p-p = C j := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
  have ha : u+taylor t p = p+C j := (sub_eq_iff_eq_add.mp hh).trans (add_comm _ _)
  refine ⟨j,fun x => ?_⟩
  have hn : ∀ᵐ z : Joining.Path Z ∂J.seq.μ,
      x.rep (z (p+C j)) = x.rep (Z.R j (z p)) := by
    obtain ⟨c,hc⟩ := x.bound
    let a : Signal Z := ⟨fun y => x.rep y,Complex.continuous_ofReal.measurable.comp x.meas,
      c,fun y => by rw [Complex.norm_real]; exact hc y⟩
    exact (J.offset h p j a).mono (fun _ hz => Complex.ofReal_injective hz)
  apply B.ext
  have he := B.pull_comp (st u t) (J.coord p) x
  have he' := B.pull_comp (J.coord p) (Z.mp j) x
  refine EventuallyEq.trans (EventuallyEq.of_eq (congrArg B.rep he)) ?_
  rw [he']
  refine (B.pull_ae _ _).trans (EventuallyEq.trans ?_ (B.pull_ae _ _).symm)
  filter_upwards [hn] with z hz
  change x.rep (z (u+taylor t p)) = _
  rw [ha]
  exact hz
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end

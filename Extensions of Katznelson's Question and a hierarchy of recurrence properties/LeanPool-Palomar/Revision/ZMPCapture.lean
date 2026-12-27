module
public import Revision.ZMPShield
public import Revision.ZMBases

/-! Capture of all relative finite-rank letters up to any prescribed degree. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging.ZeroMean
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace Matrix
namespace Realized
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'}
variable {P : Plane} {V : Times}
open Polynomial Degree
def Compatible (P : Plane) (F : Drift (B.state P.μ)) : Prop :=
  ∀ a : Pair, F.a (C a.1) a.2 = onAlg P a

theorem capture {F : Drift (B.state P.μ)} (hf : Compatible P F)
    (d : ℕ) (he : P.ergodic) (hv : Windows V) :
    ∃ Y : Base (B.state P.μ), (∀ g ∈ F.group d 0, Respect Y g) ∧
      (∀ x ∈ Y.S, Shields (B.state P.μ) (tests P V) x) ∧
      ∀ p : Poly, p.natDegree ≤ d+1 → ∀ x, Letter Y (F.group 0 p) x → x ∈ Y.S := by
  obtain ⟨Y,hm,hr⟩ := basis_maximal (hasBases P.μ)
    (H := F.group d 0) (fun _ hg => F.inverse hg)
    (by rintro _ ⟨u,t,_,rfl⟩; exact F.preserves u t) (test_zero P V)
  have inc (i : ℕ) (a : Pair) : onAlg P a ∈ F.group i 0 :=
    ⟨C a.1,a.2,by simp,(hf a).symm⟩
  refine ⟨Y,hr,hm.1.1,fun p hp x hx => Drift.captured hm hr
    (shield_letter (inc 0) (fun a => hr _ (inc d a)) hv he hm.1.1) ?_ (Nat.zero_le d) hp hx⟩
  intro y hg
  apply shield_gone hv
  have hb (n : ℤ) : F.move 0 n = onAlg P (b n) := by
    simpa [Drift.move,b] using hf (b n)
  simpa only [hb] using hg
end Realized

end Katznelson.Lifting.Averaging.ZeroMean
end

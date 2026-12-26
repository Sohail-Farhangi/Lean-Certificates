module

public import IET.ExtractionMeasurable
public import IET.CoefficientTransport
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-! # Coefficient measurability of Laurent polynomials on a countable group -/

@[expose] public section
noncomputable section
namespace IET.Extraction

open Filter MeasureTheory Module IET.Coefficient

variable {X G K : Type*} [MeasurableSpace X] [AddCommGroup G] [Field K]
  {P Q : X → Laurent G}

/-- Coefficientwise measurability. No uniform bound on support is needed. -/
def PolynomialFamily (P : X → Laurent G) : Prop :=
  ∀ g, Measurable fun x => (P x).coeff g

namespace PolynomialFamily

omit [AddCommGroup G] in
theorem const (p : Laurent G) : PolynomialFamily (fun _ : X => p) :=
  fun _ => measurable_const

theorem add (hp : PolynomialFamily P) (hq : PolynomialFamily Q) :
    PolynomialFamily (fun x => P x + Q x) := by
  intro g
  simp only [AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  exact (hp g).add (hq g)

omit [AddCommGroup G] in
theorem ite (hp : PolynomialFamily P) (hq : PolynomialFamily Q) {s : Set X} (hs : MeasurableSet s)
    [DecidablePred (· ∈ s)] : PolynomialFamily (fun x => if x ∈ s then P x else Q x) := by
  intro g
  simp only [apply_ite (fun P : Laurent G => P.coeff g)]
  exact Measurable.ite hs (hp g) (hq g)

variable [Countable G]

theorem test (hp : PolynomialFamily P) : MeasurableSet {x | P x = 0} := by
  have he : {x | P x = 0} = ⋂ g, {x | (P x).coeff g = 0} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h g => by rw [h]; rfl, fun h => by ext g; exact h g⟩
  rw [he]
  exact MeasurableSet.iInter (fun g => measurableSet_eq_fun (hp g) measurable_const)

theorem mul (hp : PolynomialFamily P) (hq : PolynomialFamily Q) :
    PolynomialFamily (fun x => P x * Q x) := by
  intro g
  have he : (fun x => (P x * Q x).coeff g) =
      (fun x => ∑' h : G, (P x).coeff h * (Q x).coeff (-h + g)) := by
    funext x
    rw [AddMonoidAlgebra.coeff_mul_apply_left,Finsupp.sum,
      tsum_eq_sum (s := (P x).coeff.support)]
    intro h hn
    rw [Finsupp.notMem_support_iff.mp hn, zero_mul]
  rw [he]
  exact Measurable.tsum (fun h => (hp h).mul (hq (-h + g)))

theorem prod {ι : Type*} (s : Finset ι) (p : ι → X → Laurent G)
    (hp : ∀ i, PolynomialFamily (p i)) : PolynomialFamily (fun x => ∏ i ∈ s, p i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using const (X := X) (1 : Laurent G)
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hp i).mul ih

end PolynomialFamily

end IET.Extraction
end

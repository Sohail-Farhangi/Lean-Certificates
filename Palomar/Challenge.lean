module
public import Witness.Concepts
public import Witness.Arbitrary
public import Mixing.SpectralTypeTheorem
public import Witness.Onto

/-!
# Multiple topological recurrence along generalized polynomials without measurable recurrence

Review interface. The target is one proposition with a single existential binder
for S, not four separate existence statements. It does not import Witness.Main,
the simultaneous selection, or the proofs of the four clauses.
-/
@[expose] public section
noncomputable section
namespace Witness.Submission
open Mixing Torus MeasureTheory Filter
open scoped Topology InnerProductSpace
universe u v w
variable {X : Type u} [MeasurableSpace X]

/-- The first three limits use the same positive-time filter.
Pullback by the involution and rigidity along the doubles are both required. -/
structure Strong (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  limit : ∀ f, Tendsto (fun n : ℕ => (T.koopmanRep step ^ n) f) (via S)
    (𝓝 (pull preserves twice f))
  doubles : ∀ f, Tendsto (fun n : ℕ => (T.koopmanRep step ^ (2*n)) f) (via S) (𝓝 f)

/-- Equation (1.4). U is Koopman pullback by the positive generator,
and V is pullback by the actual commuting involution. -/
structure Limit14 (T : Dyn X) (J : X → X) (S : Set ℕ) : Prop where
  preserves : MeasurePreserving J T.measure T.measure
  twice : Function.Involutive J
  commutes : Function.Commute (T.act step) J
  coefficients : ∀ x y : Lp ℂ 2 T.measure,
    Tendsto (fun n : ℕ => ⟪x,(T.koopmanRep step ^ n) y⟫_ℂ) (via S)
      (𝓝 ⟪x,pull preserves twice ((5/8 : ℂ) • y +
        (3/16 : ℂ) • (T.koopmanRep step y + (T.koopmanRep step)⁻¹ y))⟫_ℂ)

/-- Clause (2a). No cofinal subsystem is substituted for the specified
base here. Its measure, generator and projection are the original ones. -/
def Odometer (C : Clock X) (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (c : X → ZMod 2) (hc : Measurable c),
    let T := skew coin C.R hc
    RankTwo T C.R coin ∧
    (∀ x e, T.act step (x,e) = (C.R.act step x,e + c x)) ∧
    Kronecker T C.R Prod.fst ∧ Sheets (swap (X := X)) Prod.fst ∧
    Strong T swap S ∧ ∃ A, Avoids T S η A

/-- Clause (2b). The one-circle base used for the compact extension
is not confused with the two-circle maximal eigenfunction factor. -/
def TorusCase (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ (a b : C1) (g : C(C1,ℝ)) (θ : C1 → C1), Measurable θ ∧
    (∀ x, AnalyticAt ℝ (fun t => g (wrap t)) x) ∧
    let T := rotor a b g
    T.measure = area ∧
    (∀ p, T.act step p = (p.1+a,p.2+b+wrap (g p.1))) ∧
    AnalyticDiffeomorphism T ∧ Distal T ∧ AllOrbits T ∧ UniqueLaw T ∧
    RankTwo T (rotation m a) m ∧
    Kronecker T (rotation area (a,(2:ℕ) • b)) (quotient θ) ∧
    Sheets H (quotient θ) ∧ Strong T H S ∧
    ∃ A, IsCompact A ∧ Avoids T S η A

/-- Clause (2c), phrased for every complex scalar. -/
def Weak (X : Type u) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ T : Dyn (X × ZMod 2),
    (∀ f (z : ℂ), T.koopmanRep step f = z • f → ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c) ∧
    Strong T swap S ∧ ∃ A, Avoids T S η A

/-- Maximal spectral types on the reduced space. The test includes
all strongly mixing representations, not only Koopman representations,
and also asks for the vector-measure version without separability. -/
def Spectra (T : Dyn X) : Prop :=
  (maximalSpectralType T.koopmanZeroRep).Nonempty ∧
  ∀ {K : Type v} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (W : Rep K), IsStronglyMixing W →
      (∀ μ ∈ maximalSpectralType T.koopmanZeroRep, ∀ ν ∈ maximalSpectralType W, μ ⟂ₘ ν) ∧
      (∀ x y, dualVectorSpectralMeasure T.koopmanZeroRep x ⟂ₘ dualVectorSpectralMeasure W y)

/-- Clause (2d) together with the displayed limit, on the same system. -/
def Mild (X : Type u) [MeasurableSpace X] (S : Set ℕ) (η : ℝ) : Prop :=
  ∃ T : Dyn (X × ZMod 2),
    (∀ (f : Lp ℂ 2 T.measure) (a : ℕ → ℕ), Tendsto a atTop atTop →
      Tendsto (fun n => (T.koopmanRep step ^ a n) f) atTop (𝓝 f) →
      ∃ c : ℂ, ∀ᵐ x ∂T.measure, f x = c) ∧
    (∀ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p →
      IsUGenerated T.koopmanRep {p} ∧ InverseBound (ultrafilterOperator T.koopmanRep p) ∧
      InverseBound (ultrafilterOperator T.koopmanZeroRep p)) ∧
    Spectra.{u,v} T ∧ Limit14 T swap S ∧ ∃ A, Avoids T S η A

/-- All quantifiers shared by (1), (2a-d), and (1.4). -/
def Conclusion (C : Clock X) (η : ℝ) (S : Set ℕ) : Prop :=
  0 ∉ S ∧ S.Infinite ∧
  (∃ r : ℕ → ℕ, StrictMono r ∧ (∀ i, r i ∈ S) ∧ Tendsto r atTop (via S)) ∧
  (∃ p ∈ freeUltrafilters ZZ, atTime '' S ∈ p) ∧
  ColorReturns S ∧ AllOpenReturns.{w} S ∧
  Odometer C S η ∧ TorusCase S η ∧ Weak X S η ∧ Mild.{u,v} X S η

/-- The prescribed odometer in arbitrary coordinate presentation. -/
def TheoremA : Prop :=
  ∀ {Y : Type u} [MeasurableSpace Y] (C : Clock Y) (η : ℝ), 0 < η → η < 1/2 →
    ∃ S, Conclusion.{u,v,w} C η S

/-- Same statement for the canonical inverse limit with normalized Haar. -/
def InverseLimitTheoremA : Prop :=
  ∀ (D : Periods) (η : ℝ), 0 < η → η < 1/2 →
    ∃ S, Conclusion.{0,v,w} D.clock η S

end Witness.Submission

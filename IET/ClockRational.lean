module

public import IET.Clock

/-!
# A rational quotient frame on the good twists
-/

@[expose] public section
noncomputable section

namespace IET.Clock.Frame

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy IET.Prefix IET.QuotientLine

variable {G ι : Type*} [AddCommGroup G] {h : ℕ → G →+ ℤ} {r : G →+ ℝ}
  [MeasurableSpace Circle] [BorelSpace Circle] {s : Scales h r} {ν : Measure (Phase (Full h))}
  (F : Frame s ν)

variable [IsProbabilityMeasure ν] (A : Set (TwistSpace s)) (hA : MeasurableSet A) (ha : 0 < F.ρ A)

/-- Atomlessness on each adapted coordinate gives a rational germ field on
any positive set of twists with all their time fibres. -/
def law : Law (Polys F.k) (Fin F.k → Circle) :=
  letI := F.atomless
  phaseLaw F.μ (F.event A) (by rw [F.event_measure A hA]; exact ha)

def density (M : TwistSpace s → Measure (Phase (Times r)))
    (J : TwistSpace s → Phase (Times r) → Matrix ι ι ℂ) (z : Fin F.k → Circle) :=
  densityMatrix (M (F.T z).1) (uniform (Times r)) (J (F.T z).1) (F.T z).2

variable [Countable G] [Fintype ι] [DecidableEq ι]

theorem has_rational_frame (g : ι → G) (hg : ∀ i, 0 < r (g i))
    {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ} (hp : Widths f p)
    {H : ℝ} (hH : 0 ≤ H) 
    (M : TwistSpace s → Measure (Phase (Times r))) [∀ z, IsFiniteMeasure (M z)]
    (J : TwistSpace s → Phase (Times r) → Matrix ι ι ℂ)
    (hi : ∀ᵐ z ∂F.ρ.restrict A, ∀ i j, Integrable (fun χ => J z χ i j) (M z))
    (hs : ∀ᵐ z ∂F.ρ.restrict A, ∀ v, matrixCoeff (M z) (J z) v ≠ 0 → |clock r v| ≤ H)
    (hm : ∀ᵐ z ∂F.ρ.restrict A, Nonempty
      (Marked (F.gain ∘ g) f p F.π (clock r) (F.θ z) (uniform (Times r))
        (densityMatrix (M z) (uniform (Times r)) (J z))))
    (hj : ∀ i j, Measurable (fun x : TwistSpace s × Phase (Times r) =>
      densityMatrix (M x.1) (uniform (Times r)) (J x.1) x.2 i j)) :
    let L := F.law A hA ha
    letI := L.valuesAlgebra
    ∃ C, test (Scalars F.k) (L.germs (F.density M J)) C = 1 := by
  obtain ⟨P,q,hq,he⟩ := F.boundary g hg hp hH A M J hi hs hm hj
  exact (F.law A hA ha).has_frame P q hq (F.density M J) he

end IET.Clock.Frame

end

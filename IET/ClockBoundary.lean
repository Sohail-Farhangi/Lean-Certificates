module

public import IET.ClockFrame
public import IET.HierarchyFibre

/-!
# Applying the boundary lemma to the actual clock coordinates

The chosen set of twists need only have positive marginal probability.
The induced test on the adapted torus uses exactly its inverse image
under the explicit coordinate change.
-/

@[expose] public section
noncomputable section

namespace IET.Clock.Frame

open Filter MeasureTheory Mixing IET.Boundary IET.Hierarchy IET.Prefix IET.QuotientLine

variable {G ι : Type*} [AddCommGroup G] {h : ℕ → G →+ ℤ} {r : G →+ ℝ}
  [MeasurableSpace Circle] {s : Scales h r} {ν : Measure (Phase (Full h))}
  (F : Frame s ν)

def event (A : Set (TwistSpace s)) : Set (Fin F.k → Circle) := F.T ⁻¹' (A ×ˢ Set.univ)

theorem event_measure (A : Set (TwistSpace s)) (hA : MeasurableSet A) :
    Measure.pi F.μ (F.event A) = F.ρ A := by
  rw [event,F.preserving.measure_preimage (hA.prod MeasurableSet.univ).nullMeasurableSet,
    Measure.prod_prod,measure_univ,mul_one]

variable [IsProbabilityMeasure ν]

theorem event_nonsingular (A : Set (TwistSpace s)) :
    QuasiMeasurePreserving F.T ((Measure.pi F.μ).restrict (F.event A))
      ((F.ρ.restrict A).prod (uniform (Times r))) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact F.preserving.quasiMeasurePreserving.restrict (fun _ hx => hx)

variable [Countable G] [Fintype ι] [DecidableEq ι]

/-- In the original letter lattice, a positive height is all that is
needed for the cone. The measurability of the twist, the monomial
splitting, the adapted product law and the Haar time law are supplied
by the frame. -/
theorem boundary (g : ι → G) (hg : ∀ i, 0 < r (g i))
    {f : ℕ → ι → List ι} {p : ℕ → ι → ℝ} (hp : Widths f p)
    {H : ℝ} (hH : 0 ≤ H) (A : Set (TwistSpace s))
    (M : TwistSpace s → Measure (Phase (Times r))) [∀ z, IsFiniteMeasure (M z)]
    (J : TwistSpace s → Phase (Times r) → Matrix ι ι ℂ)
    (hi : ∀ᵐ z ∂F.ρ.restrict A, ∀ i j, Integrable (fun χ => J z χ i j) (M z))
    (hs : ∀ᵐ z ∂F.ρ.restrict A, ∀ v, matrixCoeff (M z) (J z) v ≠ 0 → |clock r v| ≤ H)
    (hm : ∀ᵐ z ∂F.ρ.restrict A, Nonempty
      (Marked (F.gain ∘ g) f p F.π (clock r) (F.θ z) (uniform (Times r))
        (densityMatrix (M z) (uniform (Times r)) (J z))))
    (hj : ∀ i j, Measurable (fun x : TwistSpace s × Phase (Times r) =>
      densityMatrix (M x.1) (uniform (Times r)) (J x.1) x.2 i j)) :
    ∃ (P : Matrix ι ι (Polys F.k)) (q : Polys F.k), q ≠ 0 ∧
      ∀ᵐ z ∂(Measure.pi F.μ).restrict (F.event A),
        (P.map (evaluation z) * densityMatrix (M (F.T z).1) (uniform (Times r))
          (J (F.T z).1) (F.T z).2).trace = evaluation z q := by
  classical
  let _ : Countable (Times r) := (QuotientAddGroup.mk'_surjective r.ker).countable
  have hg' (i : ι) : 0 < clock r (F.π ((F.gain ∘ g) i)) := by
    rw [Function.comp_apply,F.time_gain]
    exact hg i
  obtain ⟨C,hC,_,_,hK,_⟩ := hp.forward_data _ _ _ hg'
  refine boundary_relation F.π (clock r) (clock_injective r) (forwardLimit (F.gain ∘ g) f p)
    H C hH hC hK _ _ _ F.w F.w_measurable
    (fun z => densityMatrix (M z) (uniform (Times r)) (J z)) hj ?_
    F.T (F.event_nonsingular A) (.of_forall F.eval_split)
  filter_upwards [hi,hs,hm] with z hiz hsz hmz
  exact hmz.some.goodFibre hp hg' (clock_injective r) hH hiz hsz

end IET.Clock.Frame

end

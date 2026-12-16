module
public import Katznelson.CutReading

/-! All the unconditional diagram, finite-color, trigger and reading results, together with the sole remaining finite averaging hypothesis. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

open Palette
variable {S : Set Profile} (P : Plan S) {A : Fleet}

namespace Layout
variable (F : Layout A) (h : Ready A) (n : ℕ) (z : Digits)

open Limit Filter Topology MeasureTheory
open scoped Tower.Chain

/-- Lemma 19.1, with the actual reader and one common lag per question. -/
theorem read_limit [MeasurableSpace (Stream V)] [BorelSpace (Stream V)]
    (C : Model (display (F.print P h)))
    {μ : ProbabilityMeasure C.space} (hi : C.act.InvariantLaw μ)
    {p : Profile} (hp : assigned C p μ) :
    Tendsto (fun i => (graphLaw C.act μ (F.deck.D A i) : Measure (C.space × C.space))
      (C.eye.test (p (ask i)))) atTop (𝓝 1) :=
  (F.counts P h).read_limit (F.scan P h) C hi hp

theorem necessary : 0 ∉ (archive P h (F.deck.D A)).forbidden ∧
    Necessary (archive P h (F.deck.D A)).forbidden S := by
  have h₀ := no_zero (encoded (encodes P F h))
  refine ⟨h₀,?_⟩
  intro X τ c m a b ne T hm hn
  exact force_cardinal hm hn h₀ (repeated h _) Routing.total (available P h _)

theorem conclude (hS : IsClosed S)
    (hp : ∀ f, Continuous f → Nonempty (Moment (display (F.print P h)) f)) :
    Prescribes (archive P h (F.deck.D A)).forbidden S :=
  finite_inputs hS (repeated h _) Routing.total (available P h _) (encodes P F h)
    (F.scan P h) (F.counts P h) hp

end Layout

end Katznelson.Routing
end

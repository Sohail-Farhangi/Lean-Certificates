module
public import Covers.TopologyLaw
public import Covers.Anti
public import Covers.SelectLaw

/-! Unifying the universal obstruction with the exact binary model. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Tempo
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom Stages Spin Charts

variable {S : Set Profile} {D : Device S} (B : Tempo D)
open scoped ENNReal


def Result (S : Set Profile) :=
  ∃ R : Set ℕ, 0 ∉ R ∧ Necessary R S ∧
    ∃ Y : Binary, Y.Avoids R ∧ ElevenHits Y ∧ Nonempty (S ≃ₜ Y.act.Boundary)

variable {B} {γ : ℕ → ℝ≥0∞}

theorem Classifies.result (H : B.Classifies γ) (hs : IsClosed S) (ha : Antichain S)
    (hf : Supplied D.A) : Result S := by
  obtain ⟨C⟩ := B.exposed
  obtain ⟨f,he,h⟩ := Eleven.select C.move Routing.total (B.labels.all_tests hf)
  exact ⟨B.R,B.positive,
    Eleven.necessary (B.labels.directed B.positive) Routing.total (B.labels.all_tests hf),
    C.model,B.avoids C,B.eleven C,H.transfer ha hs C f he h⟩

theorem Result.back {W : Set Profile} (h : Result W) (e : S ≃ₜ W) : Result S := by
  obtain ⟨R,h0,hR,Y,hY,hc,⟨g⟩⟩ := h
  refine ⟨R,h0,?_,Y,hY,hc,⟨e.trans g⟩⟩
  intro X τ c m b a n T hm hr
  obtain ⟨i⟩ := hR T hm hr
  exact ⟨e.toEquiv.toEmbedding.trans i⟩

end Katznelson.Eleven.Tempo
end

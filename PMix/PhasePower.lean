module

public import PMix.PhasePath
public import PMix.OrbitFirm

/-! # A recurrent pair of close eigenfields forces an ordinary powered coboundary -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


variable {ν : P.Law A}

theorem phase_power (ht : P.Transport A ν)
    (h : A.Firm (P.pt 0) (ν 0)) (hn : ¬ (∀ᵐ q ∂ν 0, q.1 = q.2)) :
    ∃ d > 0, ∀ z : ℕ → Book (n+2), P.Tracks z →
      Good (ν 0) ((P.rows A 0).voice (z 0)) d →
      (∃ᶠ j in atTop, Good (ν j) ((P.rows A j).voice (z j)) d) →
      ∃ k : ℕ, 0 < k ∧ Coboundary (P.rows A 0).area (P.rows A 0).V
        ((P.rows A 0).voice (z 0 ^ k)) := by
  let C := P.rows A 0
  have : IsProbabilityMeasure C.area := A.probability _
  have : IsProbabilityMeasure (ν 0) := h.1.prob
  have hs : Separated C.area (ν 0) := h.separated A hn
  have he : ErgodicLaw (action C.V) C.area := by
    change ErgodicLaw _ (A.Frame (P.pt 0)).area
    rw [← h.1.first]
    exact push_ergodic (V:=action C.V.together) measurable_fst h.1.erg
      (fun t ↦ ⟨t,.of_forall fun _ ↦ rfl⟩)
  obtain ⟨d,hd,hg⟩ := hs.power (T:=C.V) C.v_area h.1.vert h.1.erg
  refine ⟨d,hd,?_⟩
  intro z hz h₀ hr
  have hf : ∃ᶠ j in atTop, Good (ν 0) (P.voices A z j) d :=
    hr.mono fun j hj ↦ (P.from_start A j).rewind_good _ _ (P.initial A ht j) (hz.1 j) hj
  obtain ⟨k,hk,hp⟩ := hg (P.rescaling A hz) h₀ hf
  exact ⟨k,hk,(C.voiced ((hz.1 0).pow k)).coboundary C.v_area he hp⟩

end Path
end PMix.Reversal.Atlas

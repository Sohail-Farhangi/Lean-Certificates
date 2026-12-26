module

public import IET.LocalPairedPaths

/-! # Concluding the marked process construction -/

@[expose] public section
noncomputable section
namespace IET.Chart.Dynamics

open IET.Clock IET.Boundary IET.Compress Filter MeasureTheory Set Mixing
open scoped Topology Classical Matrix

variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {m c : ℝ} {N : ℕ}
  {ht : IntervalModel 0 1 Compress.uniform T} {f : Lp ℂ 2 Compress.uniform}

local notation "Ω" => X T ι (vectorLaw ht f) m c N

set_option maxHeartbeats 1000000 in
theorem pairing_exists [MeasurableSpace Circle] [BorelSpace Circle] [Fact (0 < c)]
    (ho : Ordinary 0 1 T) (hl : Live ht.preserves f) (hn : ‖f‖ = 1)
    (hι : 2 ≤ Fintype.card ι) {μ : Measure Ω} [IsProbabilityMeasure μ] (hμ : Ergodic shift μ) :
    ∃ (k a t : ℕ) (M : Mark T ι (vectorLaw ht f) m c N k a t) (L : ℝ), 0 ≤ L ∧
      (∀ᵐ x ∂μ, M.Ready x) ∧ (∀ x : Ω, Tendsto (dilation x) atTop atTop) ∧
      Nonempty (M.Pairing μ L) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  let _ : CompactSpace Ω := Dynamics.compact ht hl Fact.out
  let _ : IsProbabilityMeasure (vectorLaw ht f) := Clock.vector_probability ht.unitary f hn
  have hd := Clock.vector_rajchman ht.unitary f (by rw [ht.unitary_eq]; exact hl.decay)
  obtain ⟨k,a,t,M,hg⟩ := mark_exists hd hμ
  obtain ⟨δ,L,hδ,hL,h⟩ := Dynamics.bounds T ι (vectorLaw ht f) m N
    (show 0 < c from Fact.out) hι
  have hb (x : Ω) := dilation_grows x hδ (fun y => (h y).2)
  refine ⟨k,a,t,M,L,hL,Mark.Good.all_ae hμ.toMeasurePreserving hg,hb,?_⟩
  exact M.paired hd hμ hg hb hL (fun y i => ((h y).1 i).2)
    (fun x => Mark.original_adjoint ho hl x hδ (fun y i => ((h y).1 i).1))

end IET.Chart.Dynamics
end

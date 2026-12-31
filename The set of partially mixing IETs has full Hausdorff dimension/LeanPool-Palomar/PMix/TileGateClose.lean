module

public import PMix.TileGate

/-! # A mass comparison forces an approximate phase identity at a crossing -/
@[expose] public section
noncomputable section
namespace PMix.Sectors.Board.Rows
open Set MeasureTheory Filter
open scoped Topology
variable {K : Subfield ℝ} {e : K} {n : ℕ} [NeZero n] {B : Board e n}
    (C : B.Rows) {ν : Measure C.Points}

open PMix.Twist PMix.Variation PMix.Zip Period
open scoped Classical Matrix
variable {z w : Book (n+1)} {p : C.Points} {s t : ℝ}

variable {i k : Fin (n+1)} {a b : ℝ}


theorem gate_close [Countable K] [IsProbabilityMeasure C.area] {g : C.Points → ℂ}
    (hz : Tuned z) (hg : IsPhase g)
    (hi : Hull.Fixed C.area (action C.V) (C.voice z) g)
    {c : Fin (n+1) → ℂ} {r : ℝ}
    (h : ∀ l, C.area.real (C.tile l ∩ {p | 3*r ≤ ‖g p-c l‖}) < b)
    (hm : 2*b ≤ C.area.real (C.gate t i k)) :
    ‖c i - z (Pi.single i 1)*c k‖ < 6*r := by
  let D (l : Fin (n+1)) := C.tile l ∩ {p | 3*r ≤ ‖g p-c l‖}
  let E := D i ∪ C.V.move t ⁻¹' D k
  have hm' : MeasurableSet (D k) := (C.mtile _).inter
    (measurableSet_le measurable_const (hg.1.sub measurable_const).norm)
  have hE : C.area.real E < 2*b := by
    rw [two_mul]
    refine (measureReal_union_le _ _).trans_lt (add_lt_add (h i) ?_)
    rw [(C.v_area t).measureReal_preimage hm'.nullMeasurableSet]
    exact h k
  by_contra hn
  apply (not_le.mpr hE)
  refine hm.trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_))
  filter_upwards [hi t] with p hp
  rintro ⟨hl,hu,hc⟩
  by_contra he
  have h₁ : ‖g p-c i‖ < 3*r := lt_of_not_ge fun h₁ ↦ he (Or.inl ⟨hl,h₁⟩)
  have h₂ : ‖g (C.V.move t p)-c k‖ < 3*r := lt_of_not_ge fun h₂ ↦ he (Or.inr ⟨hu,h₂⟩)
  change C.voice z t p * g (C.V.move t p) = g p at hp
  rw [voice,hc] at hp
  apply hn
  refine (norm_sub_le_norm_sub_add_norm_sub _ (g p) _).trans_lt ?_
  rw [norm_sub_rev (c i),← hp,← mul_sub,norm_mul,hz.unit,one_mul,hp]
  linarith

end PMix.Sectors.Board.Rows

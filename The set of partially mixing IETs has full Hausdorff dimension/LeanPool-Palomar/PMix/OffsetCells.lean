module

public import PMix.OffsetTerminal
public import PMix.ExactTransfer

/-! # From nonzero-offset cells to alignment in the original interval

A cell may have a different offset, expansion sequence and multiplicity
column from every other cell. Only the constants need to be shared.
-/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
namespace PMix.Offset

variable {P : Constants} {X : Type*} [MeasurableSpace X]
  {m : Measure X} [IsFiniteMeasure m] {d : ℕ → X → ℝ}
  {E F : Set X}

/-- A whole overlap, in initial coordinates. The cell height can be smaller
than that of its containing rectangle; there is no lower bound on its mass. -/
def Cell (P : Constants) (m : Measure X) (d : ℕ → X → ℝ) (F : Set X) : Prop :=
  ∃ (S : ℕ → ℝ) (r b w : ℝ), Scales P S ∧ P.lo ≤ r ∧ r ≤ P.hi ∧
    0 < |b| ∧ |b| < P.δ ∧ 0 ≤ w ∧ m.real F ≤ w * r ∧
    ∀ l : ℕ, 0 < l → P.δ < |S l * b| → |S l * b| ≤ P.ε →
      Nonempty (Retained P (S l) r (S l * b) w (fun k ↦ S k / S l)
        (fun k ↦ ∫ x in F, d k x ∂m))

omit [IsFiniteMeasure m] in
theorem Cell.mean (hf : Cell P m d F) :
    ∀ᶠ k in atTop, P.γ * m.real F ≤ ∫ x in F, d k x ∂m := by
  obtain ⟨S,r,b,w,hs,hr,hr',hb,hb',hw,harea,hget⟩ := hf
  obtain ⟨l,hl,hlb,hub,hU⟩ := hs.intermediate hb hb'
  obtain ⟨H⟩ := hget l hl hlb hub
  exact H.mean (hs.pos l) hr hr' hw (P.delta_pos.trans hlb) hub hU harea

theorem Cell.escapes (hf : Cell P m d F)
    (hd : ∀ k, Measurable (d k)) (hm : MeasurableSet F)
    (hb : ∀ k x, d k x ∈ Icc 0 P.D) :
    Escapes m d (P.γ/2) ((P.γ/2)/P.D) F := by
  refine Escapes.of_mean P.gamma_pos P.diam hm hd ?_ (fun k x _ ↦ (hb k x).2) hf.mean
  intro k
  refine Integrable.of_bound (hd k).aestronglyMeasurable P.D (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (hb k x).1]
  exact (hb k x).2

variable [MetricSpace X]

/-- Quantifiers for the collar, the cell diameters and the uniform escape
constant. No asymptotic displacement lower bound on arbitrary subsets is
part of these data. -/
def Cells (P : Constants) (m : Measure X) (E : Set X) (d : ℕ → X → ℝ) : Prop :=
  ∀ c b : ℝ, 0 < c → 0 < b → ∃ r : ℝ, 0 < r ∧ ∀ᶠ a in atTop,
    ∃ (C : Set X) (s : Finset ℕ) (F : ℕ → Set X),
      m.real C ≤ c ∧ PairwiseDisjoint (↑s) F ∧
      (∀ i ∈ s, MeasurableSet (F i)) ∧
      (∀ i ∈ s, ∀ x ∈ F i, ∀ y ∈ F i, dist x y < b) ∧
      (∀ i ∈ s, Cell P m d (F i)) ∧
      ∀ x ∈ Eᶜ, x ∉ C → d a x < r → ∃ i ∈ s, x ∈ F i

theorem Cells.overlaps (h : Cells P m E d)
    (hd : ∀ k, Measurable (d k)) (hb : ∀ k x, d k x ∈ Icc 0 P.D) :
    ∃ ε η : ℝ, 0 < ε ∧ 0 < η ∧ SmallOverlaps m E d ε η := by
  refine ⟨P.γ / 2, (P.γ/2)/P.D, half_pos P.gamma_pos,
    div_pos (half_pos P.gamma_pos) P.diam, ?_⟩
  intro c b hc hb'
  obtain ⟨r,hr,hcells⟩ := h c b hc hb'
  refine ⟨r,hr,?_⟩
  filter_upwards [hcells] with a ha
  obtain ⟨C,s,F,he,hp,hm,hs,hf,hcover⟩ := ha
  exact ⟨C,s,F,he,hp,hm,hs, fun i hi ↦ (hf i hi).escapes hd (hm i hi) hb,hcover⟩

end PMix.Offset

module

public import PMix.OffsetUniform

/-! # A geometric criterion on one full overlap -/

@[expose] public section
noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal
namespace PMix.Offset

variable {P : Constants} {r b w : ℝ}
  {X : Type*} [MeasurableSpace X] {u : X → ℝ} {m : Measure X} {F : Set X}
  {d : ℕ → X → ℝ} {S : ℕ → ℝ}

theorem normalized_area (hu : Measurable u) (hw : 0 ≤ w) (hb : |b| ≤ r)
    (hmap : (m.restrict F).map u = ENNReal.ofReal w • volume.restrict (window r b)) :
    m.real F ≤ w * r := by
  have h := push_volume hu hw hmap hb
  rwa [measureReal_restrict_apply_univ] at h

/-- Geometric comparison data at a single fixed intermediate depth.
The horizontal bound is tested on each occurrence separately. -/
structure Midpoint (P : Constants) (S : ℕ → ℝ) (r b : ℝ) (l : ℕ)
    (m : Measure X) (F : Set X) (u : X → ℝ) (d : ℕ → X → ℝ) where
  column : Column P (S l) r
  word : Bands column
  g : ℕ → Fin P.d → ℝ × ℝ → ℝ
  measurable : ∀ k i, Measurable (g k i)
  bounded : ∀ k i y, g k i y ∈ Icc 0 P.D
  displacement : ∀ᶠ k in atTop, P.R ≤ (S k / S l) * |S l * b| → P.κ ≤
    ∑ i, ∫ z in Ioo 0 (column.height i), ∫ ξ in Ioo 0 (column.width i), g k i (z,ξ)
  comparison : ∀ᶠ k in atTop, ∀ i, ∀ j ∈ word.keys i,
    ∀ᵐ x ∂m.restrict F, x ∈ word.band u b i j →
      ∀ᵐ ξ ∂volume.restrict (Ioo 0 (column.width i)),
        g k i (word.coord u i j x,ξ) ≤ d k x + 2 / (S k / S l)

variable [IsFiniteMeasure m]

theorem Cell.of_midpoint (hs : Scales P S) (hr : P.lo ≤ r) (hr' : r ≤ P.hi)
    (hb : 0 < |b|) (hb' : |b| < P.δ) (hw : 0 ≤ w)
    (hu : Measurable u) (hmap : (m.restrict F).map u =
      ENNReal.ofReal w • volume.restrict (window r b))
    (hd : ∀ k, Measurable (d k)) (hd' : ∀ k x, d k x ∈ Icc 0 P.D)
    (hmid : ∀ l : ℕ, 0 < l → P.δ < |S l * b| → |S l * b| ≤ P.ε →
      Nonempty (Midpoint P S r b l m F u d)) : Cell P m d F := by
  have hdε : P.δ ≤ P.ε := div_le_self P.eps_pos.le P.expansion.le
  have hbr : |b| ≤ r := (hb'.le.trans hdε).trans
    ((P.eps_height.le.trans (half_le_self P.low.le)).trans hr)
  refine ⟨S,r,b,w,hs,hr,hr',hb,hb',hw,normalized_area hu hw hbr hmap,?_⟩
  intro l hl hlb hub
  obtain ⟨H⟩ := hmid l hl hlb hub
  let G := H.word.pieces (hs.pos l) hu hw hmap
  refine ⟨G.retain (hs.pos l) hw hub (fun k ↦ div_pos (hs.pos k) (hs.pos l))
    hd hd' H.measurable H.bounded H.displacement ?_⟩
  filter_upwards [H.comparison] with k hk
  intro i
  apply (ae_restrict_iff' (H.word.pooled_measurable hu b i)).mpr
  filter_upwards [(eventually_all_finset (H.word.keys i)).mpr (hk i)] with x hx
  intro hx'
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hx'
  have hcoord : G.coord i x = H.word.coord u i j x := H.word.level_eq hj hxj
  rw [hcoord]
  exact hx j hj hxj

end PMix.Offset

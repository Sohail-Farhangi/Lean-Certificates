module

public import PMix.ChartGeneric
public import PMix.ChartFinite

/-! # Stability of the test rectangles at generic points -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



theorem slice_limit {z : ℕ → Plane} (i : Fin (n+2)) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2 ≠ 0) (hd : p.2 ≠ δ/6) :
    ∀ᶠ j in atTop, z j ∈ testAt U ω δ i (b j) ↔ p ∈ sliceAt u.val.1.1 i (δ/6) := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have ht := (A.delay_limit (show 0 ≤ δ/6 by linarith [A.reg.rich.pos])).comp hbig
  filter_upwards [fixed_piece (A.Frame u) hw hz.fst_nhds hu i,
    fixed_Ico tendsto_const_nhds ht hz.snd_nhds hv hd] with j hx hy
  exact and_congr hx hy

theorem away_ends {s : ℝ} (a : p.2-s ∈ (A.layout u).field)
    (h : s ∉ (A.layout u).field) (d : s+(-(δ/6)) ∉ (A.layout u).field) :
    p.2 ≠ 0 ∧ p.2 ≠ δ/6 := by
  constructor
  · intro he
    rw [he,zero_sub] at a
    exact h (by simpa only [neg_neg] using (A.layout u).field.neg_mem a)
  intro he
  rw [he] at a
  apply d
  rw [← sub_eq_add_neg,← neg_sub]
  exact (A.layout u).field.neg_mem a

end Admitted
end PMix.Reversal.Atlas

module
public import Witness.Control
/-! At each step any previous finite set of protected times may be
specified, and both the next odometer index and the frequency may
be required to exceed any lower bound. -/
@[expose] public section
noncomputable section
namespace Witness.Torus
open MeasureTheory Set Filter Metric
open scoped Topology

variable {T : ℕ → Tile} {e : ℕ → ℝ}

abbrev Words (T : ℕ → Tile) (e : ℕ → ℝ) := ∀ j, Encoded (T j) (e j) (e j)

def Small (w : Wave) (q : ℕ) (a : C1) (j M : ℕ) (δ : ℝ) : Prop :=
  ∀ z : ℂ, ‖z‖ ≤ (j:ℝ)+1 → ‖w.cob q a z‖ < δ/((M:ℝ)+1)

structure Resonant (P : ℕ → ℕ) (W : Words T e) (a b : C1) : Prop where
  dense : HitsBoxes P a b
  frequent : ∀ (j M k : ℕ), ∃ q ≥ k, Small (W j).w q a j M (e j)

theorem resonate {P : ℕ → ℕ} (hp : Tendsto P atTop atTop) (W : Words T e)
    (he : ∀ j, 0 < e j) : ∃ a b, Resonant P W a b := by
  choose r hr h using fun j M q : ℕ =>
    (W j).w.precision q ((j:ℝ)+1) (div_pos (he j) (show 0 < (M:ℝ)+1 by positivity))
  obtain ⟨a,b,hd,hg⟩ := angles P hp r hr
  refine ⟨a,b,hd,fun j M k => ?_⟩
  obtain ⟨q,hq,hq'⟩ := hg j M k
  exact ⟨q,hq,h j M q a hq'⟩

variable {P : ℕ → ℕ} {W : Words T e} {a b : C1}

structure Need where
  k : ℕ
  threshold : ℕ
  M : ℕ
  F : C(C1,ℝ)

theorem Resonant.next (h : Resonant P W a b) (hp : Tendsto P atTop atTop)
    (he : ∀ j, 0 < e j) (j : ℕ) (s : Need) :
    ∃ q i : ℕ, 0 < q ∧ Small (W j).w q a j s.M (e j) ∧
      s.k ≤ i ∧ s.threshold ≤ P i ∧ Control (T j) a b q (P i) s.F (e j) (W j).radius := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp
    (control h.dense (T j) s.F (he j) (W j).pos)
  obtain ⟨q,hq,hs⟩ := h.frequent j s.M (n+1)
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hp.eventually (eventually_ge_atTop s.threshold))
  obtain ⟨i,hi,hu⟩ := hn q (by omega) (max k s.k)
  exact ⟨q,i,by omega,hs,by omega,hk _ (by omega),hu⟩
end Witness.Torus

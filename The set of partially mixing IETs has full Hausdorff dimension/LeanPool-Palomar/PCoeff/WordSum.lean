module

public import PCoeff.Gauge

/-! # Summing over all words without finiteness of the dictionary -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


theorem all_summable (hp : p ∈ Icc G.a G.b) (n : ℕ) :
    Summable (fun w : Word ι n ↦ G.wt p w) := by
  have h1 : Summable (fun w : Word ι 1 ↦ G.wt p w) :=
    .of_nonneg_of_le (fun _ ↦ (G.wt_pos _ _).le) (G.mono_wt hp.1) G.moment
  induction n with
  | zero => exact (hasSum_fintype _).summable
  | succ n ih =>
    rw [← (Fin.appendEquiv (α := ι) n 1).summable_iff]
    exact .of_nonneg_of_le (fun _ ↦ (G.wt_pos _ _).le)
      (fun w ↦ G.wt_upper hp w.1 w.2)
      ((ih.mul_of_nonneg h1 (fun _ ↦ (G.wt_pos _ _).le)
        (fun _ ↦ (G.wt_pos _ _).le)).mul_left G.K)

def term (E : Set (Word ι n)) (p : ℝ) : Word ι n → ℝ := E.indicator (G.wt p)
def mass (E : Set (Word ι n)) (p : ℝ) := ∑' w, G.term E p w

theorem term_nn (E : Set (Word ι n)) (p : ℝ) (w : Word ι n) : 0 ≤ G.term E p w :=
  by
    by_cases h : w ∈ E <;> simp [term,h,(G.wt_pos p w).le]

theorem term_le (E : Set (Word ι n)) (p : ℝ) (w : Word ι n) :
    G.term E p w ≤ G.wt p w := by
  by_cases h : w ∈ E
  · simp [term,h]
  simpa only [term,indicator_of_notMem h] using (G.wt_pos p w).le

theorem sums (hp : p ∈ Icc G.a G.b) (E : Set (Word ι n)) :
    Summable (G.term E p) :=
  .of_nonneg_of_le (G.term_nn E p) (G.term_le E p) (G.all_summable hp n)

theorem mass_nn (E : Set (Word ι n)) (p : ℝ) : 0 ≤ G.mass E p :=
  tsum_nonneg (G.term_nn E p)

end Gauge
end Pressure
end PMix.Fixed

module

public import PMix.ProbeDisplacement
public import PMix.ProbeOrigin

/-! # Uniformly short shifts of each continuity event -/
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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem samples_short {ε : ℝ} (he : 0 < ε) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hm : MeasurableSet S)
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∃ F > 0, ∀ᶠ j in atTop, ∀ i < ⌈F*U.scaleAt ω (b j)⌉₊,
      moves (exchange (evenOrder n) (U.family.parameter ω)) (A.chain.hits (b j) S) i ≤ ε := by
  apply short_window (s:=fun j ↦ U.scaleAt ω (b j)) he (fun j ↦ A.scale_pos _)
  intro m k htop hk
  have hf : (A.Frame u).fault ((A.Frame u).token ⁻¹' S) 0 = ∅ := by
    ext a
    simp [Sectors.Board.Rows.fault,(A.Frame u).V.zero]
  have h := A.hit_displacement (b:=b ∘ m) (k:=k) (hbig.comp htop) (hb.comp htop)
    le_rfl hk hm hs
  rw [hf,measureReal_empty] at h
  exact h

end Admitted
end PMix.Reversal.Atlas

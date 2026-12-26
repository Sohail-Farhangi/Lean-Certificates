module

public import IET.LocalState

/-!
# Stability of approximations under coordinate limits

We allow a fixed subalphabet here. This is the point needed for
compactness when a candidate limit has zero widths.
-/

@[expose] public section
noncomputable section

namespace IET.Chart

open Filter MeasureTheory Set IET.Boundary Mixing
open scoped Topology

variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
  {L : Layout ι} {P : Layout κ} {r : ι → ℝ} {s : κ → ℝ}
  {ε δ : ℝ}

/-- Enough slack to regard any δ-approximation of L as an ε-approximation
of P, by keeping the letters specified by e. -/
structure Slack (L : Layout ι) (P : Layout κ) (e : κ → ι) (r : ι → ℝ) (s : κ → ℝ)
    (ε : ℝ) : Prop where
  x : ∀ i, |L.x (e i) - P.x i| < ε / 4
  y : ∀ i, |L.y (e i) - P.y i| < ε / 4
  w : ∀ i, |L.w (e i) - P.w i| < ε / 4
  time : ∀ i, |r (e i) - s i| < ε / 4

variable {e : κ → ι}

theorem Slack.core (h : Slack L P e r s ε) (hd : δ < ε / 4) (i : κ) :
    P.core i ε ⊆ L.core (e i) δ := by
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp (h.x i)
  obtain ⟨hw₁,hw₂⟩ := abs_lt.mp (h.w i)
  exact Ioo_subset_Ioo (by linarith) (by linarith)

def Slack.change (h : Slack L P e r s ε) (hd : δ < ε / 4) (hp : 0 < ε)
    (A : Approx T L r δ) : Approx T P s ε where
  B := A.B
  h := A.h ∘ e
  d := A.d ∘ e
  small := by linarith [A.small]
  time i := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (A.time (e i))
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (h.time i)
    simp only [Function.comp_apply]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  horiz i := by
    obtain ⟨h₁,h₂⟩ := abs_le.mp (A.horiz (e i))
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (h.x i)
    obtain ⟨h₅,h₆⟩ := abs_lt.mp (h.y i)
    simp only [Function.comp_apply]
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  good i := by
    have hs := h.core hd i
    have hb := A.good (e i)
    refine ⟨fun z hz => hb.first z (hs hz), ?_, fun z hz => hb.shift z (hs hz)⟩
    intro l hl
    obtain ⟨a,ha⟩ := hb.level l hl
    exact ⟨a,fun z hz => ha z (hs hz)⟩

variable {K : ℕ → Layout ι} {R : ℕ → ι → ℝ}

/-- Convergence on a selected collection of letters. -/
structure Matches (K : ℕ → Layout ι) (R : ℕ → ι → ℝ)
    (P : Layout κ) (s : κ → ℝ) (e : κ → ι) : Prop where
  x : ∀ i, Tendsto (fun n => (K n).x (e i)) atTop (𝓝 (P.x i))
  y : ∀ i, Tendsto (fun n => (K n).y (e i)) atTop (𝓝 (P.y i))
  w : ∀ i, Tendsto (fun n => (K n).w (e i)) atTop (𝓝 (P.w i))
  time : ∀ i, Tendsto (fun n => R n (e i)) atTop (𝓝 (s i))

theorem Matches.eventually_slack (h : Matches K R P s e) (hp : 0 < ε) :
    ∀ᶠ n in atTop, Slack (K n) P e (R n) s ε := by
  have ht {f : ℕ → ℝ} {a : ℝ} (hf : Tendsto f atTop (𝓝 a)) :
      ∀ᶠ n in atTop, |f n - a| < ε/4 := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hf _ (by positivity : 0 < ε/4)
  filter_upwards [eventually_all.mpr (fun i => ht (h.x i)),
    eventually_all.mpr (fun i => ht (h.y i)), eventually_all.mpr (fun i => ht (h.w i)),
    eventually_all.mpr (fun i => ht (h.time i))]
    with n h₁ h₂ h₃ h₄ using ⟨h₁,h₂,h₃,h₄⟩

theorem Matches.realized (h : Matches K R P s e)
    (hr : ∀ n, Realized T (K n) (R n)) : Realized T P s := by
  intro ε hε
  obtain ⟨n,hn⟩ := (h.eventually_slack hε).exists
  exact ⟨hn.change (by linarith : ε/8 < ε/4) hε (hr n _ (by positivity)).some⟩

end IET.Chart

end

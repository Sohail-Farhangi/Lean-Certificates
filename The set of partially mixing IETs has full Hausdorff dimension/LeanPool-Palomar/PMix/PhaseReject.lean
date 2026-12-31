module

public import PMix.TwistReject
public import PMix.PhaseTorsion

/-! # The pair recurrence criterion for rejecting a sampled phase law -/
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


variable {ν : P.Law A} {π : Measure (Book (n+2))}

def Revisits (ν : P.Law A) (x : Book (n+2)) :=
  ∃ z : ℕ → Book (n+2), z 0 = x ∧ P.Tracks z ∧ MapClusterPt x atTop z ∧
    ∀ m : ℕ, Good (ν 0) ((P.rows A 0).voice x) (1/((m:ℝ)+1)) →
      ∃ᶠ j in atTop, Good (ν j) ((P.rows A j).voice (z j)) (1/((m:ℝ)+1))

theorem phase_reject (ht : P.Transport A ν) (h : A.Firm (P.pt 0) (ν 0))
    (hn : ¬ (∀ᵐ q ∂ν 0, q.1 = q.2)) (hu : ∀ᵐ x ∂π, Tuned x)
    (hh : ∀ᵐ x ∂π, ∀ᵐ y ∂π, ¬ Torsion (quotient x y))
    (hr : ∀ᵐ x ∂π, ∀ᵐ y ∂π, P.Revisits A ν (quotient x y)) :
    (P.rows A 0).Rejects (ν 0) π := by
  obtain ⟨d,hd,hg⟩ := P.phase_torsion A ht h hn
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hl : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨m,hm⟩ := (hl.eventually (gt_mem_nhds hd)).exists
  have : IsProbabilityMeasure (ν 0) := h.1.prob
  refine (P.rows A 0).rejects_of_gap h.1.vert h.1.erg hu
    (show 0 < r m by unfold r; positivity) ?_
  filter_upwards [hh,hr] with x hx hr'
  filter_upwards [hx,hr'] with y hy hr''
  obtain ⟨z,he,hz,hc,hf⟩ := hr''
  intro ha
  apply hy
  rw [← he] at hc ⊢
  have hb := hf m ha
  rw [← he] at ha
  exact hg z hz (fun s ↦ (ha s).trans (le_of_lt hm))
    (hb.mono fun j hj s ↦ (hj s).trans (le_of_lt hm)) hc

end Path
end PMix.Reversal.Atlas

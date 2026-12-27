module
public import Revision.TBottom

/-! Simultaneous nil-test returns, with no fixed bound on the return time. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open NilBohr.Alweiss
variable {n : ℕ}

def WordHit (c : State n) (i : Fin n) (d : Token) (k L : ℕ) (η ε : ℝ) :=
  ∃ S : Set ℕ, S.Finite ∧ HitsAt S k η ∧ ∀ s ∈ S, L < s ∧ dist (c.1^s) (c.2 (i,d)) < ε

theorem hit_open (i : Fin n) (d : Token) (k L : ℕ) (η ε : ℝ) :
    IsOpen {c | WordHit c i d k L η ε} := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨S,hS,hh,h⟩
  have ha : ∀ᶠ w : State n in 𝓝 c, ∀ s ∈ S, dist (w.1^s) (w.2 (i,d)) < ε := by
    rw [eventually_all_finite hS]
    intro s hs
    exact ((continuous_fst.pow s).dist (cont_j (i,d))).continuousAt.eventually
      (gt_mem_nhds (h s hs).2)
  exact ha.mono fun _ hw => ⟨S,hS,hh,fun s hs => ⟨(h s hs).1,hw s hs⟩⟩

theorem hit_generic (i : Fin n) (d : Token) (k L : ℕ) {η ε : ℝ} (hη : 0 < η) (he : 0 < ε) :
    ∀ᶠ c in genericF n, WordHit c i d k L η ε := by
  apply perturb (hit_open ..)
  intro ψ _ V hv K
  have hu := (tilt_cont ψ).continuousAt (x := J i d) (Metric.ball_mem_nhds _ he)
  obtain ⟨u,hc,hv',S,hS,hh,h⟩ := bottom_test i d hv hu k L hη
  refine ⟨gauge hc,gauge_tri hc,hv',fun j _ => gauge_fixed hc j,S,hS,hh,fun s hs =>
    ⟨(h s hs).1,?_⟩⟩
  change dist ((tilt _ _)^s) (tilt _ _) < _
  rw [← tilt_pow,tilt_pair,tilt_pair,gauge_fixed hc (i,d)]
  exact (h s hs).2

end Katznelson.Stack
end

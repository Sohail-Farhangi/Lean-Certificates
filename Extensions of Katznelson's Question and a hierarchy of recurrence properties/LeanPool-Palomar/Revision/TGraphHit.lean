module
public import Revision.TGraphs

/-! The graph conditions persist in the Baire construction. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open Classical
variable {n : ℕ} {i j : Fin n}

def EdgeHit (c : State n) (i j : Fin n) (d : Token) (q : ℕ) (ε : ℝ) :=
  ∃ (A B : Network q) (r : ℕ), ∀ a b, A.E a b → ∀ u v, B.E u v →
    dist (c.2 (i,joint A B r a b u v)) (c.2 (j,d)) < ε

theorem edge_open (i j : Fin n) (d : Token) (q : ℕ) (ε : ℝ) :
    IsOpen {c | EdgeHit c i j d q ε} := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨A,B,r,h⟩
  have ha : ∀ᶠ w : State n in 𝓝 c, ∀ a b, A.E a b → ∀ u v, B.E u v →
      dist (w.2 (i,joint A B r a b u v)) (w.2 (j,d)) < ε := by
    refine eventually_all.mpr fun a => eventually_all.mpr fun b =>
      eventually_all.mpr fun hab => eventually_all.mpr fun u => eventually_all.mpr fun v =>
      eventually_all.mpr fun huv => ?_
    exact ((cont_j _).dist (cont_j _)).continuousAt.eventually (gt_mem_nhds (h a b hab u v huv))
  exact ha.mono fun _ hw => ⟨A,B,r,hw⟩

theorem edge_generic (hij : i < j) (d : Token) {q : ℕ} (hq : 2 ≤ q) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ c in genericF n, EdgeHit c i j d q ε := by
  apply perturb (edge_open ..)
  intro ψ _ V hv K
  have hu := (tilt_cont ψ).continuousAt (x := J j d) (Metric.ball_mem_nhds _ he)
  obtain ⟨τ,hτ,hD,hK,A,B,r,h⟩ := graph_stage hij d (insert (j,d) K) hq hu
  have hj : tilt τ (J j d) = J j d := hK (j,d) (mem_insert_self ..)
  refine ⟨τ,hτ,hD.symm ▸ mem_of_mem_nhds hv,fun k hk => hK _ (mem_insert_of_mem hk),
    A,B,r,fun a b hab u v huv => ?_⟩
  change dist (tilt _ _) (tilt _ _) < _
  rw [tilt_pair,tilt_pair,hj]
  exact h a b hab u v huv

end Katznelson.Stack
end

module

public import PMix.TileGateLimit

/-! # Uniform rigidity of the finite transition tests over all limit states -/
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


open PMix.Twist Figure
variable {i k : Fin (n+2)} {v : ℕ → U.states ω}


theorem gate_uniform (i : Fin (n+2)) {ε : ℝ} (he : 0 < ε) :
    ∃ r > 0, ∀ (u : U.states ω) (c z : Fin (n+2) → ℂ),
      (∀ l, ‖c l‖ = 1) → (∀ l, ‖z l‖ = 1) → A.GateTest u c z r → dist (z i) 1 < ε := by
  by_contra! hn
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose v f g hc hz hh hb using fun j ↦ hn (r j) (by unfold r; positivity)
  have hm := isCompact_univ_pi fun _ : Fin (n+2) ↦ isCompact_sphere (0:ℂ) 1
  obtain ⟨⟨u,c,z⟩,⟨hu,hc',hz'⟩,a,ha,ht⟩ := ((U.state_compact ω A.reg).prod
    (hm.prod hm)).tendsto_subseq (x:=fun j ↦ ((v j).val,f j,g j))
    (fun j ↦ ⟨(v j).property,fun l _ ↦ by simp [hc],fun l _ ↦ by simp [hz]⟩)
  let w : U.states ω := ⟨u,hu⟩
  have hw := (A.layout w).board.pos
  have hl : z i = 1 := edge_forces hw (A.free_state w) c z
    (fun l ↦ by simpa using hc' l (mem_univ l)) (fun l ↦ by simpa using hz' l (mem_univ l))
    (fun _ _ h ↦ A.gate_limit (v:=v ∘ a) (u:=w) (f:=f ∘ a) (g:=g ∘ a)
      ht.fst_nhds ht.snd_nhds.fst_nhds ht.snd_nhds.snd_nhds (hr.comp ha.tendsto_atTop)
      (fun j ↦ hh (a j)) h) i
  have ht' : ε ≤ dist (z i) 1 :=
    ge_of_tendsto ((tendsto_pi_nhds.mp ht.snd_nhds.snd_nhds i).dist tendsto_const_nhds)
      (.of_forall fun j ↦ hb (a j))
  rw [hl,dist_self] at ht'
  exact he.not_ge ht'

end Admitted
end PMix.Reversal.Atlas

module

public import PMix.ChartInstant
public import PMix.TrueNear
public import PMix.ChartSquare

/-! # Stable aligned endpoints in a moving chart -/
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



def returnRegion (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (ε : ℝ) :=
  domain (U.wAt ω j) (U.rAt ω j) ∩ (Prod.fst ∘ source (U.family.parameter ω)
    (U.scaleAt ω j)) ⁻¹' nearSet (exchange (evenOrder n) (U.family.parameter ω)) k ε

theorem from_trail {i : Fin (n+2)} {q : Plane} {l l' : List (Fin (n+2))}
    (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hp : p.1 ∈ piece (reversal (n+1)).top u.val.1.1 i)
    (hy : p.2 ∈ Ico 0 (u.val.1.2 i))
    (hq : q.1 ∈ piece (reversal (n+1)).top u.val.1.1 i)
    (a : Trail u.val.1.1 u.val.1.2 (p.1,p.2+t) l q)
    (hl : ticks u.val.1.2 l = t) (hl' : ticks u.val.1.2 l' = t)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2+t ∉ (A.layout u).field)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, p ∈ returnRegion U ω (b j) (A.instant l' (b j)) ε := by
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  have ft := ticks_limit l' hb
  rw [hl'] at ft
  have fz := (tendsto_const_nhds (x := p.1)).prodMk_nhds (ft.const_add p.2)
  obtain ⟨hk,_,Q,fq,h⟩ := Trail.stable (A.Frame u) a hw hr fz hu hv
  have fi := tendsto_pi_nhds.mp hr i
  filter_upwards [h,fixed_piece (A.Frame u) hw (tendsto_const_nhds (x := p.1)) hu i,
    fixed_piece (A.Frame u) hw fq.fst_nhds hk i,fi.eventually (lt_mem_nhds hy.2),
    (A.chain.mesh_zero.comp hbig).eventually (gt_mem_nhds he)] with j hj ha hc hi hm
  have hz : p.2 ∈ Ico 0 (U.rAt ω (b j) i) := ⟨hy.1,hi⟩
  have eq := ticks_unique (A.layout u).board (l := l) (l' := l') (hl.trans hl'.symm)
    (U.rAt ω (b j))
  change Trail (U.wAt ω (b j)) (U.rAt ω (b j)) (p.1,p.2+ticks (U.rAt ω (b j)) l')
    l (Q j) at hj
  have hh := hj.time
  rw [eq] at hh
  rw [← A.instant_ticks] at hj
  exact ⟨⟨i,ha.mpr hp,hz⟩,le_trans ((U.stage ω (b j)).returned (p := p) (q := Q j)
    (k := A.instant l' (b j)) (A.scale_pos _) (ha.mpr hp) hz (hc.mpr hq)
    (add_right_cancel hh) hj) (le_of_lt hm)⟩

end Admitted
end PMix.Reversal.Atlas

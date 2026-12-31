module

public import PCoeff.LineageCapture
public import PCoeff.LineageFreedom
public import PCoeff.FabricCross
public import PMix.TileGateLimit
public import PMix.TileGateUniform
public import PMix.TileExits

/-! # Coboundaries have asymptotically trivial exit phases -/
@[expose] public section
noncomputable section

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist Sheet
variable {i k : Fin (n+2)} {v : ℕ → U.states ω}


theorem gate_positive (hu : Tendsto (fun j ↦ (v j).val) atTop (𝓝 u.val))
    (he : Cross U.ch.row u.val.1.1 i k) :
    ∃ d > 0, ∀ᶠ j in atTop, d ≤ (A.Frame (v j)).area.real ((A.Frame (v j)).gate δ i k) := by
  obtain ⟨a,b,hab,h⟩ := he.persists (u:=fun j ↦ (v j).val.1.1) hu.fst_nhds.fst_nhds
  have hd := A.reg.rich.pos
  refine ⟨(b-a)*δ,mul_pos (sub_pos.mpr hab) hd,?_⟩
  filter_upwards [h] with j hj
  have : IsProbabilityMeasure (A.Frame (v j)).area := A.probability _
  exact (A.Frame (v j)).gate_mass hab hj.1 hj.2.1 hj.2.2.1 hj.2.2.2 hd
    (by rw [A.roof]; exact A.lower_roof _ _) (by rw [A.roof]; exact A.lower_roof _ _)

def GateTest (u : U.states ω) (c z : Fin (n+2) → ℂ) (r : ℝ) :=
  ∀ i k, 2*r ≤ (A.Frame u).area.real ((A.Frame u).gate δ i k) →
    ‖c i - z i*c k‖ < 6*r

theorem gate_limit {r : ℕ → ℝ} {c z : Fin (n+2) → ℂ} {f g : ℕ → Fin (n+2) → ℂ}
    (hu : Tendsto (fun j ↦ (v j).val) atTop (𝓝 u.val))
    (hc : Tendsto f atTop (𝓝 c)) (hz : Tendsto g atTop (𝓝 z)) (hr : Tendsto r atTop (𝓝 0))
    (hg : ∀ j, A.GateTest (v j) (f j) (g j) (r j)) (he : Cross U.ch.row u.val.1.1 i k) :
    c i = z i * c k := by
  obtain ⟨d,hd,h⟩ := A.gate_positive hu he
  have hl := ((tendsto_pi_nhds.mp hc i).sub
    ((tendsto_pi_nhds.mp hz i).mul (tendsto_pi_nhds.mp hc k))).norm
  have ht : Tendsto (fun j ↦ 2*r j) atTop (𝓝 0) := by
    simpa only [mul_zero] using hr.const_mul 2
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  rw [← mul_zero (6:ℝ)]
  refine le_of_tendsto_of_tendsto hl (hr.const_mul 6) ?_
  filter_upwards [h,ht.eventually (gt_mem_nhds hd)] with j hj hk
  exact (hg j i k ((le_of_lt hk).trans hj)).le

end Admitted
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}


open PMix.Twist Sheet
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
  have hl : z i = 1 := (A.Frame w).cross_forces (A.free_state w) c z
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
end PMix.Lineage.Atlas
end

section
namespace PMix.Lineage.Atlas
open PMix.Fixed.Fabric
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.m} {δ : ℝ} {D : Settings U.mat}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation


open PMix.Twist PMix.Sectors
variable {z : ℕ → Book (n+2)}


theorem coboundary_exits (hz : P.Tracks z)
    (hc : Coboundary (P.rows A 0).area (P.rows A 0).V ((P.rows A 0).voice (z 0)))
    (i : Fin (n+2)) :
    Tendsto (fun j ↦ z j (Pi.single i 1)) atTop (𝓝 1) := by
  obtain ⟨g,hg,hi⟩ := hc
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨r,hr,h⟩ := A.gate_uniform i he
  filter_upwards [P.tile_late A hz hg hi hr hr] with j hj
  choose c hu hh using hj
  refine h (P.pt j) c (fun l ↦ z j (Pi.single l 1)) hu (fun l ↦ (hz.1 j).unit _) ?_
  intro l k hk
  let R := P.rows A j
  have : IsProbabilityMeasure R.area := A.probability _
  have M := P.from_start A j
  exact R.gate_close (P.sings A hz j) (Route.recode_unit (c:=P.scale j) _ _ (hz.1 0) hg)
    (M.recode_fixed _ _ (P.steers A hz j) (hz.1 0) hi) hh hk

end Path
end PMix.Lineage.Atlas
end

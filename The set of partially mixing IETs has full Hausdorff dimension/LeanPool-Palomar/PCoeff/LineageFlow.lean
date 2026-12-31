module

public import PCoeff.LineageGap
public import PCoeff.LineageDelay
public import PCoeff.LineageSlices
public import PCoeff.LineageStable
public import PMix.ChartResolve
public import PMix.ChartFlow
public import PMix.ChartTarget

/-! # Agreement between translated scans and the limiting flow -/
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



def resolve (U : Atlas n) (ω : ℕ → Fin U.m) (j : ℕ) (p : Plane) :=
  (U.stage ω j).scan (source U.docket (U.parameter ω) (U.scaleAt ω j) p)

theorem scan_limit {z : ℕ → Plane}
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p.1 ∈ base u.val.1.1) (hy : 0 ≤ p.2)
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2 ∉ (A.Frame u).field) :
    let q := (A.Frame u).read ((A.Frame u).put p.1 p.2)
    q.1 ∉ (A.Frame u).field ∧ q.2 - p.2 ∈ (A.Frame u).field ∧
      Tendsto (fun j ↦ resolve U ω (b j) (z j)) atTop (𝓝 q) := by
  obtain ⟨l,q,hq⟩ := trail_exists (r:=(A.Frame u).r) (A.Frame u).valid (A.Frame u).pos (by rw [A.roof]; exact A.min_roof u) A.reg.rich.pos hp hy
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.Frame u).w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.Frame u).r) := by rw [A.roof]; exact hb.fst_nhds.snd_nhds
  have hev := Trail.stable (A.Frame u) hq hw hr hz hu hv
  obtain ⟨kx,ky,Q,fq,h⟩ := hev
  dsimp only
  rw [Trail.read (A.Frame u) hq]
  refine ⟨kx,ky,fq.congr' ?_⟩
  filter_upwards [h] with j hj
  exact ((U.stage ω (b j)).scan_trail (U.normalized ω) (A.scale_pos _) hj).symm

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



def translate (U : Atlas n) (ω : ℕ → Fin U.m) (t : ℝ) (j : ℕ) (p : Plane) :=
  (U.stage ω j).scan (toss U.docket (U.parameter ω) (delay U ω t j)
    (source U.docket (U.parameter ω) (U.scaleAt ω j) p))

def flow (u : U.states ω) (t : ℝ) (p : Plane) :=
  (A.Frame u).read ((A.Frame u).V.move t ((A.Frame u).put p.1 p.2))

theorem flow_limit {z : ℕ → Plane} (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain U.ch.row u.val.1.1 (A.Frame u).r)
    (hu : p.1 ∉ (A.Frame u).field) (hv : p.2+t ∉ (A.Frame u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    (A.flow u t p).1 ∉ (A.Frame u).field ∧
    (A.flow u t p).2 - (p.2+t) ∈ (A.Frame u).field ∧
    Tendsto (fun j ↦ translate U ω t (b j) (z j)) atTop (𝓝 (A.flow u t p)) := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := U.docket.sound
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.Frame u).pos i hi
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add ((A.delay_limit ht).comp hbig))
  have hm := A.scan_limit (p := (p.1,p.2+t)) hb hs hx (add_nonneg hy.1 ht) hu hv
  unfold flow
  rw [(A.Frame u).up]
  refine ⟨hm.1,hm.2.1,hm.2.2.congr' ?_⟩
  filter_upwards [hz'] with j hj
  exact congrArg (U.stage ω (b j)).scan (source_shift (R₀:=U.docket) (x := U.parameter ω)
    (z j).1 (A.scale_pos (b j)) hj (delay U ω t (b j)))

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



theorem flow_meas (u : U.states ω) (t : ℝ) : Measurable (A.flow u t) :=
  (A.Frame u).read_meas.comp (((A.Frame u).vertical_meas t).comp ((A.Frame u).mput))

theorem flow_read (u : U.states ω) (t : ℝ) (a : (A.Frame u).Points) :
    A.flow u t ((A.Frame u).read a) = (A.Frame u).read ((A.Frame u).V.move t a) := by
  have h : (A.Frame u).put ((A.Frame u).read a).1 ((A.Frame u).read a).2 = a :=
    (A.Frame u).put_inside a
  rw [flow,h]

def target (u : U.states ω) (i : Fin (n+2)) :=
  (A.Frame u).read ⁻¹' sliceAt U.ch.row u.val.1.1 i (δ/6)

theorem limit_mass (u : U.states ω) (t : ℝ) (i : Fin (n+2)) :
    volume.real (dispute (A.flow u t) (sliceAt U.ch.row u.val.1.1 i (δ/6)) ∩
      domain U.ch.row u.val.1.1 (A.Frame u).r) =
    (A.Frame u).area.real ((A.Frame u).fault (A.target u i) t) :=
  scan_loss (E := A.target u i) (read_area (A.Frame u)) (A.flow_meas u t)
    (slice_meas U.ch.row _ _ _) ((A.Frame u).v_area t) (Eventually.of_forall fun _ ↦ Iff.rfl)
    (Eventually.of_forall (A.flow_read u t))

end Admitted
end PMix.Lineage.Atlas
end

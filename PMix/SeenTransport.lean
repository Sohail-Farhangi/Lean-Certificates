module

public import PMix.SeenCarried

/-! # Compatibility of the intrinsic pair laws under the return maps -/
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



variable {k : ℕ → ℕ} {J : ProbabilityMeasure Graph}

variable {v : U.states ω}

variable {L : ProbabilityMeasure Graph}

theorem on_read {p : Plane} (hp : p ∈ domain v.val.1.1 v.val.1.2) :
    (A.Frame v).read ((A.Frame v).put p.1 p.2) = p := by
  obtain ⟨i,hi,hy⟩ := hp
  exact Return.read_piece (A.Frame v) hi hy

theorem carry_decode (h : Both v L) (u : U.states ω) :
    (A.Frame u).decode ∘ Prod.map (A.unwind u) (A.unwind u) =ᵐ[(L : Measure Graph)]
      Return.pairMap (A.Frame u) (A.Frame v) u.val.2.1 ∘ (A.Frame v).decode := by
  have hd := ae_restrict_mem (μ := (volume : Measure Plane))
    (domain_meas v.val.1.1 v.val.1.2)
  have he (p : Plane) (hp : p ∈ domain v.val.1.1 v.val.1.2) :
      (A.Frame u).put (A.unwind u p).1 (A.unwind u p).2 =
      Return.unwrap (A.Frame u) (A.Frame v) u.val.2.1 ((A.Frame v).put p.1 p.2) := by
    let z := (A.Frame v).put p.1 p.2
    change _ = (A.Frame u).put (u.val.2.1*((A.Frame v).read z).1)
      (u.val.2.1⁻¹*((A.Frame v).read z).2)
    rw [show (A.Frame v).read z = p from A.on_read hp]
    exact (A.Frame u).put_inside _
  filter_upwards [h.fst.quasiMeasurePreserving.ae hd,h.snd.quasiMeasurePreserving.ae hd]
    with z hx hy
  exact Prod.ext (he _ hx) (he _ hy)

theorem intrinsic_step (h : U.Link u.val v.val) (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (hb' : Tendsto (fun j ↦ U.cell ω (b j+1)) atTop (𝓝 v.val))
    (hj : Tendsto (fun j ↦ seen U ω (b j) (k j)) atTop (𝓝 J))
    (hl : Tendsto (fun j ↦ seen U ω (b j+1) (k j)) atTop (𝓝 L)) :
    MeasurePreserving (Return.pairMap (A.Frame u) (A.Frame v) u.val.2.1)
      (A.intrinsic v L) (A.intrinsic u J) := by
  have hf := ((A.returns h).pair_emb (A.Frame u) (A.Frame v)).measurable
  have hm := A.both (b := fun j ↦ b j+1) (u := v) hb' hl
  have hc := A.carried h hb hb' hj hl
  refine ⟨hf,?_⟩
  rw [intrinsic,Measure.map_map hf (A.Frame v).mdecode,Measure.map_congr (A.carry_decode hm u).symm,
    ← Measure.map_map (A.Frame u).mdecode hc.measurable,hc.map_eq]
  rfl

end Admitted
end PMix.Reversal.Atlas

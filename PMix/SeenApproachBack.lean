module

public import PMix.SeenShrink

/-! # Almost everywhere convergence of recoding in moving coordinates -/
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



variable {v : U.states ω}

def unwind (u : U.states ω)  : Plane → Plane :=
  (A.Frame u).read ∘ (fun z : Plane ↦ (A.Frame u).put z.1 z.2) ∘ planeStretch u.val.2.1

theorem unwind_meas (u : U.states ω) : Measurable (A.unwind u) :=
  (A.Frame u).read_meas.comp ((Return.mput (A.Frame u)).comp
    (planeStretch_area (A.ratio u).1.ne').measurable)

theorem approach_rescan (h : U.Link u.val v.val)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain v.val.1.1 v.val.1.2),
      Weak.Approaches (rescan U ω ∘ b) (A.unwind u) p := by
  have hc := (A.ratio u).1
  have hd := (planeStretch_area hc.ne').quasiMeasurePreserving.ae
    (generic_plane (A.layout u).field 0)
  filter_upwards [ae_restrict_mem (domain_meas _ _),ae_restrict_of_ae hd]
    with p hp ⟨hx,hy⟩
  rw [add_zero] at hy
  obtain ⟨hi,hn⟩ := A.base_shrink h hp
  apply Weak.by_seq
  intro a ha z hz
  have ht : Tendsto (fun j ↦ U.shrinkAt ω (b (a j)) 1) atTop (𝓝 u.val.2.1) :=
    hb.snd_nhds.fst_nhds.comp ha
  have hf : Tendsto (fun j ↦ planeStretch (U.shrinkAt ω (b (a j)) 1) (z j))
      atTop (𝓝 (planeStretch u.val.2.1 p)) :=
    (ht.mul hz.fst_nhds).prodMk_nhds ((ht.inv₀ hc.ne').mul hz.snd_nhds)
  exact (A.scan_limit (b := b ∘ a) (hb.comp ha) hf hi hn hx hy).2.2

end Admitted
end PMix.Reversal.Atlas

module

public import PMix.SeenApproach
public import PMix.SeenOld

/-! # From convergent time ratios to the graph of the flow -/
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



variable {k : ℕ → ℕ} {v : U.states ω} {J L : ProbabilityMeasure Picture}
def actualFlow (U : Atlas n) (ω : ℕ → Fin U.L.m) (j k : ℕ) (p : Plane) :=
  (U.stage ω j).scan (toss (U.family.parameter ω) k
    (source (U.family.parameter ω) (U.scaleAt ω j) p))

theorem actualFlow_limit {z : ℕ → Plane} (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2+t ∉ (A.layout u).field)
    (hz' : ∀ᶠ j in atTop, 0 ≤ (z j).2) :
    (A.flow u t p).1 ∉ (A.layout u).field ∧
    (A.flow u t p).2 - (p.2+t) ∈ (A.layout u).field ∧
    Tendsto (fun j ↦ actualFlow U ω (b j) (k j) (z j)) atTop (𝓝 (A.flow u t p)) := by
  obtain ⟨i,hi,hy⟩ := hp
  have h := reversal_valid (n+1)
  have hx : p.1 ∈ base u.val.1.1 :=
    piece_subset_base h.1 (fun j ↦ (h.2.2 j).1) (A.layout u).pos i hi
  have hs := hz.fst_nhds.prodMk_nhds (hz.snd_nhds.add hk)
  have hm := A.scan_limit (p := (p.1,p.2+t)) hb hs hx (add_nonneg hy.1 ht) hu hv
  unfold flow
  rw [(A.Frame u).up]
  refine ⟨hm.1,hm.2.1,hm.2.2.congr' ?_⟩
  filter_upwards [hz'] with j hj
  exact congrArg (U.stage ω (b j)).scan (source_shift (x := U.family.parameter ω)
    (z j).1 (A.scale_pos (b j)) hj (k j))

theorem flow_approach (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p ∂volume.restrict (domain u.val.1.1 u.val.1.2),
      Weak.Approaches (fun j ↦ actualFlow U ω (b j) (k j)) (A.flow u t) p := by
  filter_upwards [ae_restrict_mem (domain_meas _ _),
    ae_restrict_of_ae (generic_plane (A.layout u).field t),
    ae_restrict_of_ae (generic_plane (A.layout u).field 0)] with p hp hh hz
  have hy : 0 ≤ p.2 := by obtain ⟨_,_,h⟩ := hp; exact h.1
  have h0 : 0 < p.2 := hy.lt_of_ne fun he ↦ hz.2 (by rw [← he,add_zero]; exact
    (A.layout u).field.zero_mem)
  apply Weak.by_seq
  intro a ha z h
  exact (A.actualFlow_limit (b := b ∘ a) (k := k ∘ a) ht (hk.comp ha) (hb.comp ha) h hp hh.1 hh.2
    (h.snd_nhds.eventually (Ici_mem_nhds h0))).2.2

end Admitted
end PMix.Reversal.Atlas

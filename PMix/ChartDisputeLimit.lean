module

public import PMix.ChartSliceLimit

/-! # Almost sure stabilization of both sides of the disagreement -/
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



theorem dispute_limit (i : Fin (n+2)) (ht : 0 ≤ t) (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) :
    ∀ᵐ p : Plane, ∀ᶠ j in atTop, p ∈ errorAt U ω δ t i (b j) ↔
      p ∈ dispute (A.flow u t) (sliceAt u.val.1.1 i (δ/6)) ∩ domain u.val.1.1 u.val.1.2 := by
  let K := (A.layout u).field
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  filter_upwards [generic_plane K 0,generic_plane K (-(δ/6)),generic_plane K t,
    generic_plane K (t+(-(δ/6)))] with p ⟨hu,hv⟩ ⟨_,hd⟩ ⟨_,htv⟩ ⟨_,htd⟩
  rw [add_zero] at hv
  rw [← add_assoc] at htd
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  have hd' := fixed_domain (A.Frame u) hw hr hz hu hv
  by_cases hp : p ∈ domain u.val.1.1 u.val.1.2
  · have hy : 0 ≤ p.2 := by obtain ⟨_,_,hy⟩ := hp; exact hy.1
    obtain ⟨hx,he,hf⟩ := A.flow_limit ht hbig hb hz hp hu htv (.of_forall fun _ ↦ hy)
    have hy₁ := A.away_ends (u := u) (p := p) (s := p.2)
      (by rw [sub_self]; exact K.zero_mem) hv hd
    have hy₂ := A.away_ends (u := u) (p := A.flow u t p) he htv htd
    filter_upwards [hd',A.slice_limit i hbig hb hz hu hy₁.1 hy₁.2,
      A.slice_limit i hbig hb hf hx hy₂.1 hy₂.2] with j hj ha hc
    exact and_congr (not_congr (iff_congr ha hc)) hj
  filter_upwards [hd'] with j hj
  exact iff_of_false (fun h ↦ hp (hj.mp h.2)) (fun h ↦ hp h.2)

end Admitted
end PMix.Reversal.Atlas

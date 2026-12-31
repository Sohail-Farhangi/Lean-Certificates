module

public import PMix.ProbeSample
public import PMix.ProbeAvoid
public import PMix.ChartDominated

/-! # Almost-everywhere convergence of the two-point tests -/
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



variable {S : Set (Fin (n+2) × ℝ)} {k : ℕ → ℕ}
open PMix.Motion

theorem break_limit (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val))
    (ht : 0 ≤ t) (hk : Tendsto (fun j ↦ (U.scaleAt ω (b j))⁻¹*(k j:ℝ)) atTop (𝓝 t))
    (hs : ((A.Frame u).area.map (A.Frame u).token) (frontier S) = 0) :
    ∀ᵐ p : Plane, ∀ᶠ j in atTop, p ∈ A.breakAt (b j) (k j) S ↔
      p ∈ dispute (A.flow u t) ((A.Frame u).tokenP ⁻¹' S) ∩ domain u.val.1.1 u.val.1.2 := by
  let K := (A.layout u).field
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 (A.layout u).board.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 (A.layout u).board.r) := hb.fst_nhds.snd_nhds
  filter_upwards [generic_plane K 0,generic_plane K t,A.token_avoid t hs] with p
    ⟨hu,hv⟩ ⟨_,htv⟩ hs'
  rw [add_zero] at hv
  have hz : Tendsto (fun _ : ℕ ↦ p) atTop (𝓝 p) := tendsto_const_nhds
  have hd := fixed_domain (A.Frame u) hw hr hz hu hv
  by_cases hp : p ∈ domain u.val.1.1 u.val.1.2
  · have hy : 0 ≤ p.2 := by obtain ⟨_,_,hy⟩ := hp; exact hy.1
    obtain ⟨hx,he,hf⟩ := A.actualFlow_limit ht hk hb hz hp hu htv (.of_forall fun _ ↦ hy)
    have hn : (A.flow u t p).2 ∉ K := by
      intro h
      exact htv (by simpa using K.sub_mem h he)
    have hq : A.flow u t p ∈ domain u.val.1.1 u.val.1.2 := read_domain (A.Frame u) _
    filter_upwards [hd,A.sample_limit hbig hb hz hp hu hv (hs' hp).1,
      A.sample_limit hbig hb hf hq hx hn (hs' hp).2] with j hj ha hc
    exact and_congr (not_congr (iff_congr ha hc)) hj
  filter_upwards [hd] with j hj
  exact iff_of_false (fun h ↦ hp (hj.mp h.2)) (fun h ↦ hp h.2)

end Admitted
end PMix.Reversal.Atlas

module

public import PMix.ProbeSource
public import PMix.ProbeToken
public import PMix.ProbeFloor
public import PMix.ProbeBreak

/-! # Convergence of moving samples at every continuity point -/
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

theorem sample_limit {z : ℕ → Plane} (hbig : Tendsto b atTop atTop)
    (hb : Tendsto (U.cell ω ∘ b) atTop (𝓝 u.val)) (hz : Tendsto z atTop (𝓝 p))
    (hp : p ∈ domain u.val.1.1 u.val.1.2)
    (hu : p.1 ∉ (A.layout u).field) (hv : p.2 ∉ (A.layout u).field)
    (hs : (A.Frame u).tokenP p ∉ frontier S) :
    ∀ᶠ j in atTop, z j ∈ A.sampleAt (b j) S ↔ (A.Frame u).tokenP p ∈ S := by
  let C := A.Frame u
  let B := (A.layout u).board
  let a := C.put p.1 p.2
  have he : C.read a = p := by
    obtain ⟨i,hi,hy⟩ := hp
    exact Return.read_piece C hi hy
  have h₁ : p.1 ∈ piece (reversal (n+1)).top B.w (C.label a) := by
    rw [← he]; exact Return.in_piece C a
  have hy : p.2 ∈ Ico 0 (B.r (C.label a)) := by
    rw [← he]; exact C.ht_in a
  have hh : (A.Frame u).tokenP p = (C.label a,p.2) :=
    by
      have hv : C.ht a = p.2 := congrArg Prod.snd he
      exact Prod.ext rfl hv
  have hw : Tendsto (U.wAt ω ∘ b) atTop (𝓝 B.w) := hb.fst_nhds.fst_nhds
  have hr : Tendsto (U.rAt ω ∘ b) atTop (𝓝 B.r) := hb.fst_nhds.snd_nhds
  have h0 : p.2 ≠ 0 := fun he' ↦ hv (he'.symm ▸ (A.layout u).field.zero_mem)
  have h₂ := fixed_Ico tendsto_const_nhds (tendsto_pi_nhds.mp hr (C.label a))
    hz.snd_nhds h0 hy.2.ne
  have h₃ := lower_tendsto (A.scale_top.comp hbig) hz.snd_nhds
    (hy.1.lt_of_ne (Ne.symm h0))
  rw [hh] at hs ⊢
  filter_upwards [fixed_piece C hw hz.fst_nhds hu (C.label a),h₂,
    fixed_event hs (tendsto_const_nhds.prodMk_nhds h₃)] with j hj kj lj
  exact (A.chain.hits_source (S:=S) (p:=b j) (z:=z j) (hj.mpr h₁) (kj.mpr hy)).trans lj

end Admitted
end PMix.Reversal.Atlas

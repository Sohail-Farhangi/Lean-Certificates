module

public import PMix.AccessIsolation

/-! # A uniform isolation alternative for the components of a recording -/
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
variable {g : X → U.states ω} {p : X → Graph}

variable [StandardBorelSpace X] [Nonempty X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {w : X → Y}
    {I : Type*} {T : I → X → X} {R : ℤ → X → X}
    (H : Components.Frame μ T w R) [Countable I] [MeasurableEq Y]

theorem isolated_recording {τ : I → X → ℝ} (L : A.Recording μ w R T g p τ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b > 0, ∀ᵐ x ∂μ,
      let C := A.Frame (g x)
      let ν := A.sampled g p H.kernel x
      A.Joining (g x) ν ∧ ((∀ᵐ q ∂ν, q.1 = q.2) ∨
        ∀ E : Set C.Points, MeasurableSet E → C.Layer E →
        (∀ᶠ s : ℝ in atTop, 2*ε < C.area.real (C.fault E s)) → b < ν.real (C.clash E)) := by
  obtain ⟨S⟩ := Path.sizes (D := D) A.reg.rich.pos hε
  obtain ⟨M⟩ := Isolation.mesh S.mesh
  have hu := A.components H L
  have ht := A.stack_law H L.obs L.freeze L.link L.stack
  have hk := A.offset_returns (κ := H.kernel) (H.levels 1) L.geom L.obs
    (mul_pos (M.pos (n+1)) (M.pos (n+1)))
  refine ⟨S.k/4/(2*S.L),div_pos (div_pos S.pos (by norm_num)) (mul_pos zero_lt_two S.length),?_⟩
  have hr := ae_all_iff.mpr fun i : ℕ ↦ ((H.levels 1).iterate i).quasiMeasurePreserving.ae
    (L.link.and (hu.and ht))
  filter_upwards [hu,hk,hr] with x hx hc hh
  refine ⟨hx,or_iff_not_imp_left.mpr ?_⟩
  intro hn E hm he hd
  obtain ⟨u,hu'⟩ := eventually_atTop.1 hd
  let Q : U.Path ω := ⟨fun i ↦ g ((R 1)^[i] x),fun i ↦ by
    rw [Function.iterate_succ_apply']
    exact (hh i).1⟩
  let ρ := A.sampled g p H.kernel
  let J : Q.Law A := fun j ↦ ρ ((R 1)^[j] x)
  have hs : Q.Transport A J := by
    intro i
    let F (y : X) := MeasurePreserving (Return.pairMap (A.Frame (g ((R 1)^[i] x)))
      (A.Frame (g y)) (g ((R 1)^[i] x)).val.2.1) (ρ y) (ρ ((R 1)^[i] x))
    change F ((R 1)^[i+1] x)
    rw [Function.iterate_succ_apply']
    exact (hh i).2.2
  exact Q.from_motion A (E := E) hε (show 0 < max (1:ℝ) u from zero_lt_one.trans_le (le_max_left _ _)) hm he (fun s hs ↦ hu' s ((le_max_right _ _).trans hs.le))
    S M hs (fun i ↦ (hh i).2.1) (hc hx hn)

end Admitted
end PMix.Reversal.Atlas

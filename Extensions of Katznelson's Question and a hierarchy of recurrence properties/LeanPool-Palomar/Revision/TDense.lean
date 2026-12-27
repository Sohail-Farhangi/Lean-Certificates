module
public import Revision.TState

/-! A finite-reservation criterion for dense open conditions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


variable {n : ℕ}

theorem perturb {p : State n → Prop} (ho : IsOpen {c | p c})
    (h : ∀ ψ : Motion (X n), Tri ψ 0 → ∀ V ∈ 𝓝 (D n),
      ∀ K : Finset (Item n), ∃ τ, Tri τ 0 ∧ tilt τ (D n) ∈ V ∧
        (∀ j ∈ K, tilt τ (J j.1 j.2) = J j.1 j.2) ∧ p (chart (ψ*τ))) :
    ∀ᶠ c in genericF n, p c := by
  refine often ho (fun ψ hψ U hU => ?_)
  obtain ⟨V,hV,W,hW,hw⟩ := mem_nhds_prod_iff.mp hU
  have hv : (tilt ψ) ⁻¹' V ∈ 𝓝 (D n) := (tilt_cont ψ).continuousAt hV
  choose τ ht hh hf hg using h ψ hψ _ hv
  have ha : Tendsto (fun K => (chart (ψ*τ K)).2) atTop (𝓝 (chart ψ).2) := by
    rw [tendsto_pi_nhds]
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ({j} : Finset (Item n))] with K hK
    change tilt ψ _ = tilt (ψ*τ K) _
    rw [tilt_pair,hf K j (hK (mem_singleton_self _))]
  obtain ⟨K,hK⟩ := (ha.eventually hW).exists
  refine ⟨ψ*τ K,by simpa using hψ.comp (ht K),hw ⟨?_,hK⟩,hg K⟩
  change tilt (ψ*τ K) (D n) ∈ V
  rw [tilt_pair]
  exact hh K

theorem triangular (n : ℕ) : ∀ᶠ c in genericF n, Tri c.1 (drum.point 1) := by
  apply permanent ((tri_closed _).preimage continuous_fst)
  intro ψ h
  simpa [chart,tilt] using (h.comp D_tri).comp h.inv

theorem cont_j (j : Item n) : Continuous (fun c : State n => c.2 j) :=
  (continuous_apply j).comp continuous_snd

theorem law (n : ℕ) : ∀ᶠ c in genericF n, ∀ i : Fin n, ∀ d e : Token,
    c.2 (i,d+e) = c.2 (i,d)*c.2 (i,e) := by
  refine eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun d =>
    eventually_countable_forall.mpr fun e => ?_
  refine permanent (isClosed_eq ((continuous_apply _).comp continuous_snd)
    ((cont_j (i,d)).mul (cont_j (i,e)))) ?_
  intro ψ _
  simp only [chart,J_add,tilt_mul]

theorem final_fixed {i : Fin n} (hi : i.val+1 = n) (d : Token) :
    ∀ᶠ c in genericF n, c.2 (i,d) = J i d := by
  refine permanent (isClosed_eq ((continuous_apply _).comp continuous_snd) continuous_const) ?_
  intro ψ h
  change tilt ψ _ = _
  apply mul_inv_eq_of_eq_mul
  apply eq_of_home
  intro x
  let y := (J i d).home x
  have ha : Agree i.val x y := by
    refine ⟨rfl,fun j hj => ?_⟩
    change x.2 j = (key i d * x.2) j
    rw [Pi.mul_apply,key,single_other _ (by omega),one_mul]
  refine Prod.ext ((h.1 y).trans (h.1 x).symm) (funext fun j => ?_)
  have hh := h.2 j _ _ (ha.down (by omega : j.val ≤ i.val))
  change (ψ.home y).2 j = key i d j * (ψ.home x).2 j
  apply mul_left_cancel (a := ((ψ.home x).2 j)⁻¹)
  rw [hh]
  change (x.2 j)⁻¹ * (key i d j * x.2 j) = _
  have eq (z : Fiber n) : key i d j * z j = z j * key i d j := congrFun (key_ctr i d z) j
  rw [eq,eq,inv_mul_cancel_left,inv_mul_cancel_left]

end Katznelson.Stack
end

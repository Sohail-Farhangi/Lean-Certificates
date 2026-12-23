module
public import Witness.WeakClosed
/-! Complex Koopman coefficients on characteristic functions. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter MeasureTheory Set
open scoped InnerProductSpace Topology
variable {X : Type*} [MeasurableSpace X] {T : Dyn X}

abbrev testFn (μ : Measure X) [IsFiniteMeasure μ] {A : Set X} (h : MeasurableSet A) (a : ℂ) :=
  indicatorConstLp 2 h (measure_ne_top μ A) a

theorem inner_test {μ : Measure X} [IsFiniteMeasure μ] {A B : Set X}
    (ha : MeasurableSet A) (hb : MeasurableSet B) (a b : ℂ) (f : Lp ℂ 2 μ)
    (hf : ⇑f =ᵐ[μ] B.indicator (fun _ => b)) :
    ⟪testFn μ ha a,f⟫_ℂ = μ.real (A ∩ B) • ⟪a,b⟫_ℂ := by
  have he : f = testFn μ hb b := Lp.ext (hf.trans indicatorConstLp_coeFn.symm)
  rw [he]
  exact L2.inner_indicatorConstLp_indicatorConstLp ha hb _ _ a b

theorem koop_test (T : Dyn X) {A : Set X} (ha : MeasurableSet A) (a : ℂ) (g : ZZ) :
    ⇑(T.koopmanRep g (testFn T.measure ha a)) =ᵐ[T.measure]
      (T.act g ⁻¹' A).indicator (fun _ => a) := by
  apply (koop_ae T g _).trans
  have h : ⇑(testFn T.measure ha a) =ᵐ[T.measure] A.indicator (fun _ => a) :=
    indicatorConstLp_coeFn
  exact (T.preserves g).quasiMeasurePreserving.ae_eq_comp h

namespace Tower.Plan
variable {C : Clock X} (B : Plan C) (T : ℕ → Tile)

theorem swap_all (g : ZZ) : Function.Commute ((B.system T).act g) swap := by
  intro p
  change (B.base.act g p.1, B.coc T g p.1 + (1+p.2)) =
    (B.base.act g p.1, 1+(B.coc T g p.1 + p.2))
  rw [add_left_comm]

def V := pull (B.swap_preserves T) swap_twice

theorem short_test {D : Set (Point X)} (hd : MeasurableSet D) (b : ℂ) (g : ZZ) :
    ⇑(B.V T ((B.system T).koopmanRep g (testFn (B.system T).measure hd b))) =ᵐ[(B.system T).measure]
      (B.short T g ⁻¹' D).indicator (fun _ => b) := by
  apply (pull_ae (B.swap_preserves T) swap_twice _).trans
  apply ((B.swap_preserves T).quasiMeasurePreserving.ae_eq_comp
    (koop_test (B.system T) hd b g)).trans
  refine .of_forall fun p => ?_
  change ((B.system T).act g ⁻¹' D).indicator (fun _ => b) (swap p) = _
  have h : ((B.system T).act g ⁻¹' D).indicator (fun _ => b) (swap p) =
      D.indicator (fun _ => b) ((B.system T).act g (swap p)) := rfl
  rw [h,B.swap_all T g p]
  rfl

theorem short_coeff {A D : Set (Point X)} (ha : MeasurableSet A)
    (hd : MeasurableSet D) (a b : ℂ) (g : ZZ) :
    ⟪testFn (B.system T).measure ha a,
      B.V T ((B.system T).koopmanRep g (testFn (B.system T).measure hd b))⟫_ℂ =
    C.law.real (A ∩ B.short T g ⁻¹' D) • ⟪a,b⟫_ℂ :=
  inner_test ha (hd.preimage (B.short_meas T g)) a b _ (B.short_test T hd b g)
end Tower.Plan
end Witness

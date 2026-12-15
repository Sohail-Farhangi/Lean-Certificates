module

public import NilBohr.HKMTransfer

/-!
# Stability of bounded cocycles of arbitrary degree on dynamical cubes

For a minimal cyclic action, normalizing transfers at one invariant mean
allows us to integrate the directions one at a time. This gives a purely
topological proof of the bounded real cocycle result and the estimate
2^d times the uniform bound. The abelian Lie version follows by applying
a local logarithm coordinatewise.
-/

@[expose] public section

namespace NilBohr.HKM

open Set Function Filter FiberRecurrence Face

variable {X : Type} {d : ℕ}

/-- The signed vertex sum, with coefficient +1 at the top. -/
def alternating {A : Type} [Sub A] : ∀ d : ℕ, (X → A) → V d X → A
  | 0, f, v => f (v ∅)
  | n+1, f, v => alternating n f (hi v) - alternating n f (lo v)

theorem continuous_alternating [TopologicalSpace X] {A : Type}
    [TopologicalSpace A] [Sub A] [ContinuousSub A]
    (f : X → A) (hf : Continuous f) (d : ℕ) : Continuous (alternating d f) := by
  induction d with
  | zero => exact hf.comp (continuous_apply _)
  | succ d ih => exact (ih.comp layers_cont.snd).sub (ih.comp layers_cont.fst)

private theorem update_cons_zero (w : Fin d → ℤ) (m n : ℤ) :
    update (Fin.cons m w : Fin (d+1) → ℤ) 0 n = Fin.cons n w := by
  funext i
  cases i using Fin.cases <;> simp

private theorem update_cons_succ (w : Fin d → ℤ) (i : Fin d) (m n : ℤ) :
    update (Fin.cons m w : Fin (d+1) → ℤ) i.succ n = Fin.cons m (update w i n) := by
  funext j
  cases j using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero i)]
  | succ j =>
    by_cases hj : j = i
    · subst j
      simp
    · simp [hj]

variable [TopologicalSpace X] {T : X ≃ₜ X}

/-- The concatenation axiom restricted to cubes of actual powers. -/
def Rectangular (T : X ≃ₜ X) (a : (Fin d → ℤ) → X → ℝ) : Prop :=
  ∀ (w : Fin d → ℤ) (i : Fin d) (m n : ℤ) (x : X),
    a (update w i (m+n)) x = a (update w i m) x + a (update w i n) ((T ^ m) x)

variable [CompactSpace X] [T2Space X] [Nonempty X]

theorem rectangular_transfer (hm : ForwardMinimal T) (a : (Fin d → ℤ) → X → ℝ)
    (hc : ∀ w, Continuous (a w)) (ha : Rectangular T a)
    (B : ℝ) (hb : ∀ w x, |a w x| ≤ B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 2 ^ d * B) ∧
      ∀ w x, a w x = alternating d f (face T w (fun _ => x)) := by
  induction d generalizing B with
  | zero =>
    refine ⟨a 0,hc 0,fun x => by simpa using hb 0 x,?_⟩
    intro w x
    rw [Subsingleton.elim w 0]
    change a 0 x = a 0 ((T ^ (∑ i ∈ (∅ : Finset (Fin 0)),(0 : Fin 0 → ℤ) i)) x)
    simp
  | succ d ih =>
    let z := Classical.arbitrary X
    have h (w : Fin d → ℤ) :
        ∃ f : X → ℝ, Continuous f ∧ Centered T z f ∧ (∀ x, |f x| ≤ 2 * B) ∧
          ∀ n x, a (Fin.cons n w) x = f ((T ^ n) x) - f x := by
      refine normalized_transfer hm z (fun n => a (Fin.cons n w)) (fun _ => hc _) ?_ B
        (fun _ => hb _)
      intro m n x
      simpa only [update_cons_zero] using ha (Fin.cons 0 w) 0 m n x
    choose b hbc hbcen hbb hba using h
    have hrect : Rectangular T b := by
      intro w i m n
      have hcent := (hbcen (update w i m)).add
        ((hbcen (update w i n)).shift (2 * B) (hbb _) m)
      have he : b (update w i (m+n)) =
          fun x => b (update w i m) x + b (update w i n) ((T ^ m) x) := by
        apply Centered.unique hm (hbcen _) hcent (hbc _)
          ((hbc _).add ((hbc _).comp (T ^ m).continuous))
        intro x
        have hh := ha (Fin.cons 1 w) i.succ m n x
        simp only [update_cons_succ,hba,zpow_one] at hh
        have hcomm : T ((T ^ m) x) = (T ^ m) (T x) := by
          have he : (T ^ (1 : ℤ)) ((T ^ m) x) = (T ^ m) ((T ^ (1 : ℤ)) x) := by
            rw [zpow_zpow_apply,zpow_zpow_apply,add_comm]
          simpa using he
        rw [hcomm] at hh
        linarith
      exact congrFun he
    obtain ⟨f,hf,hfb,hfa⟩ := ih b hbc hrect (2 * B) hbb
    refine ⟨f,hf,fun x => (hfb x).trans (le_of_eq (by ring)),?_⟩
    intro w x
    have hey := hba (fun i => w i.succ) (w 0) x
    rw [show Fin.cons (w 0) (fun i => w i.succ) = w by
      funext i; cases i using Fin.cases <;> simp, hfa, hfa] at hey
    rw [alternating,hi_face,lo_face,diag_comm]
    exact hey


/-- Bounded continuous real cocycles on dynamical cubes are coboundaries.
Only concatenations of genuine orbit cubes need be checked. -/
theorem cube_transfer (hm : ForwardMinimal T) (ρ : V d X → ℝ)
    (hc : ContinuousOn ρ (Q T (Fin d)))
    (ha : Rectangular T (fun w x => ρ (face T w (fun _ => x))))
    (B : ℝ) (hb : ∀ v ∈ Q T (Fin d), |ρ v| ≤ B) :
    ∃ f : X → ℝ, Continuous f ∧ (∀ x, |f x| ≤ 2 ^ d * B) ∧
      ∀ v ∈ Q T (Fin d), ρ v = alternating d f v := by
  have hQ (w : Fin d → ℤ) (x : X) : face T w (fun _ => x) ∈ Q T (Fin d) :=
    subset_closure ⟨w,x,rfl⟩
  have hcont (w : Fin d → ℤ) : Continuous (fun x => ρ (face T w (fun _ => x))) :=
    hc.comp_continuous ((face T w).continuous.comp (continuous_pi fun _ => continuous_id))
      (hQ w)
  obtain ⟨f,hfc,hfb,hfa⟩ := rectangular_transfer hm _ hcont ha B
    (fun w x => hb _ (hQ w x))
  refine ⟨f,hfc,hfb,?_⟩
  have he : IsClosed {v | v ∈ Q T (Fin d) ∧ ρ v = alternating d f v} := by
    let C := Q T (Fin d)
    have hC : IsClosed C := isClosed_closure
    let A := {v : C | ρ v = alternating d f v}
    have hA : IsClosed A := isClosed_eq (continuousOn_iff_continuous_domRestrict.mp hc)
      ((continuous_alternating f hfc d).comp continuous_subtype_val)
    have him : {v | v ∈ C ∧ ρ v = alternating d f v} = Subtype.val '' A := by
      ext v
      exact ⟨fun h => ⟨⟨v,h.1⟩,h.2,rfl⟩,by rintro ⟨v,hv,rfl⟩; exact ⟨v.2,hv⟩⟩
    rw [him]
    exact hC.isClosedEmbedding_subtypeVal.isClosedMap A hA
  intro v hv
  exact (show v ∈ {v | v ∈ Q T (Fin d) ∧ ρ v = alternating d f v} from
    closure_minimal (by rintro _ ⟨w,x,rfl⟩; exact ⟨hQ w x,hfa w x⟩) he hv).2

end NilBohr.HKM

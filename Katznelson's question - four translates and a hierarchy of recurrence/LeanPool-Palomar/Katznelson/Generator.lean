module
public import Katznelson.Ergodic

/-! Equivalence of the integer-action convention and the homeomorphism convention for powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology

variable {X : Type} [TopologicalSpace X]

def action (T : X ≃ₜ X) : System X where
  run n x := (T^n) x
  zero x := by rw [zpow_zero,Homeomorph.one_apply]
  add n m x := by rw [zpow_add,Homeomorph.mul_apply]
  cont n := (T^n).continuous

theorem at_one (T : X ≃ₜ X) : action T 1 = (T : X → X) := by
  funext x
  change (T^(1:ℤ)) x = T x
  rw [zpow_one]

theorem at_nat (T : X ≃ₜ X) (n : ℕ) (x : X) :
    action T n x = (T : X → X)^[n] x := by
  induction n with
  | zero => rw [Nat.cast_zero,System.zero]; rfl
  | succ n ih =>
    rw [Nat.cast_succ,add_comm,System.add,at_one,ih,Function.iterate_succ_apply']

theorem at_generator (T : System X) (n : ℤ) (x : X) :
    action (T.homeo 1) n x = T n x := by
  induction n using Int.induction_on with
  | zero => rw [System.zero,System.zero]
  | succ n ih => rw [add_comm,System.add,System.add,at_one,ih]; rfl
  | pred n ih =>
    apply (T.homeo 1).injective
    rw [← at_one (T.homeo 1),← System.add,show 1+(-(n:ℤ)-1) = -(n:ℤ) by ring,ih]
    change _ = T 1 _
    rw [← System.add]
    ring_nf


theorem minimal_iff (T : X ≃ₜ X) :
    (action T).Minimal ↔ ∀ x, Dense (Set.range (fun n : ℤ => (T ^ n) x)) := by
  constructor
  · intro h x
    refine dense_iff_inter_open.mpr fun U hu hn => ?_
    obtain ⟨i,hi⟩ := h x U hu hn
    exact ⟨(T ^ i) x,hi,i,rfl⟩
  · intro h x U hu hn
    obtain ⟨_,hy,i,rfl⟩ := dense_iff_inter_open.mp (h x) U hu hn
    exact ⟨i,hy⟩

theorem returns_iff (T : X ≃ₜ X) (R : Set ℕ) (U : Set X) :
    (action T).Returns R U ↔
      ∃ n ∈ R, 0 < n ∧ (U ∩ (T : X → X)^[n] ⁻¹' U).Nonempty := by
  constructor
  · rintro ⟨n,hn,hp,x,hx,h⟩
    rw [at_nat] at h
    exact ⟨n,hn,hp,x,hx,h⟩
  · rintro ⟨n,hn,hp,x,hx,h⟩
    exact ⟨n,hn,hp,x,hx,by rw [at_nat]; exact h⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem invariant_iff (T : X ≃ₜ X) (μ : ProbabilityMeasure X) :
    (action T).InvariantLaw μ ↔ MeasurePreserving T (μ : Measure X) μ := by
  rw [← at_one T]
  exact ⟨fun h => h 1,fun h => (action T).orbit_invariant
    (ProbabilityMeasure.toMeasure_injective h.map_eq)⟩

theorem ergodic_iff (T : X ≃ₜ X) (μ : ProbabilityMeasure X) :
    (action T).ErgodicLaw μ ↔ Ergodic T (μ : Measure X) := by
  rw [System.ergodic_iff, at_one]


omit [MeasurableSpace X] [BorelSpace X] in
theorem recover (T : System X) : action (T.homeo 1) = T := by
  have he : (action (T.homeo 1)).run = T.run :=
    funext (fun i => funext (at_generator T i))
  cases T
  unfold action at he ⊢
  congr 1

def ergodics (T : X ≃ₜ X) : Set (ProbabilityMeasure X) :=
  {μ | Ergodic T (μ : Measure X)}

theorem boundary_eq (T : X ≃ₜ X) : (action T).Boundary = ergodics T :=
  Set.ext (fun μ => ergodic_iff T μ)

theorem identifies (T : System X) : T.Boundary = ergodics (T.homeo 1) := by
  rw [← boundary_eq, recover]

end Katznelson.Paper
end

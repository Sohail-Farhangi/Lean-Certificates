module

public import IET.Hilbert
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniformly finite forward orbits

The maps need not be invertible. An initial transient of bounded length
is harmless: composition on L² is an isometry and can therefore be cancelled.
-/

@[expose] public section

open Filter MeasureTheory Function
open scoped InnerProductSpace Topology

namespace IET

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The autocorrelation is exactly the norm squared along a cofinal progression. -/
theorem noDecay_of_period {U : H →ₗᵢ[ℂ] H} {p : ℕ} (hp : 0 < p) (hper : U ^ p = 1) :
    NoDecay U := by
  intro f hf
  have ht : Tendsto (fun n : ℕ => p * n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_mul_of_pos_left n hp) tendsto_id
  have he : Tendsto (fun _ : ℕ => ⟪f, f⟫_ℂ) atTop (𝓝 0) := by
    simpa only [comp_def, pow_mul, hper, one_pow, LinearIsometry.coe_one, id_eq] using hf.comp ht
  exact inner_self_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds he)

/-- The orbit is contained in a set of at most B points. A finite set
witness is used so this definition cannot hold vacuously for an infinite orbit. -/
def OrbitBound {X : Type*} (T : X → X) (B : ℕ) (x : X) : Prop :=
  ∃ s : Finset X, s.card ≤ B ∧ ∀ n : ℕ, T^[n] x ∈ s

/-- A finite forward orbit reaches its periodic part by time B.
The factorial is a common multiple of all possible periods. -/
theorem OrbitBound.periodic {X : Type*} {T : X → X} {B : ℕ} {x : X}
    (h : OrbitBound T B x) : IsPeriodicPt T (Nat.factorial B) (T^[B] x) := by
  obtain ⟨s, hs, hx⟩ := h
  have hc : s.card < (Finset.range (B + 1)).card := by
    rw [Finset.card_range]
    exact Nat.lt_succ_of_le hs
  obtain ⟨i, hi, j, hj, hne, eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hc
    (f := fun n => T^[n] x) (fun n _ => hx n)
  have aux (a b : ℕ) (hab : a < b) (hb : b ∈ Finset.range (B + 1))
      (he : T^[a] x = T^[b] x) : IsPeriodicPt T (Nat.factorial B) (T^[B] x) := by
    have hb' : b ≤ B := Nat.le_of_lt_succ (Finset.mem_range.mp hb)
    have hp : IsPeriodicPt T (b - a) (T^[a] x) := by
      change T^[b - a] (T^[a] x) = T^[a] x
      rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, he]
    have hm := hp.trans_dvd (Nat.dvd_factorial (Nat.sub_pos_of_lt hab)
      ((Nat.sub_le b a).trans hb'))
    have heq := hm.apply_iterate (B - a)
    rwa [← iterate_add_apply, Nat.sub_add_cancel (hab.le.trans hb')] at heq
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact aux i j hij hj eq
  · exact aux j i hji hi eq.symm

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {T : X → X}

/-- Composition by an iterate agrees with the corresponding power. -/
theorem koopman_pow_ae (hT : MeasurePreserving T μ μ) (n : ℕ) (f : Lp ℂ 2 μ) :
    ((Lp.compMeasurePreservingₗᵢ ℂ T hT ^ n) f : X → ℂ) =ᵐ[μ] f ∘ T^[n] := by
  rw [LinearIsometry.coe_pow]
  change ((Lp.compMeasurePreserving T hT)^[n] f : X → ℂ) =ᵐ[μ] _
  rw [Lp.compMeasurePreserving_iterate]
  exact Lp.coeFn_compMeasurePreserving f (hT.iterate n)

/-- After eliminating the initial transient, the Koopman operator has finite order. -/
theorem koopman_period_of_orbitBound (hT : MeasurePreserving T μ μ) {B : ℕ}
    (hb : ∀ᵐ x ∂μ, OrbitBound T B x) :
    (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT) ^ Nat.factorial B = 1 := by
  let U := Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT
  ext1 f
  apply (U ^ B).injective
  change (U ^ B * U ^ Nat.factorial B) f = (U ^ B) f
  rw [← pow_add, Nat.add_comm]
  apply Lp.ext
  refine (koopman_pow_ae hT _ f).trans (EventuallyEq.trans ?_ (koopman_pow_ae hT _ f).symm)
  filter_upwards [hb] with x hx
  simp only [comp_apply, iterate_add_apply]
  exact congrArg f hx.periodic

/-- The no-decay statement of Theorem A for uniformly bounded finite orbits. -/
theorem noDecay_of_orbitBound (hT : MeasurePreserving T μ μ) {B : ℕ}
    (hb : ∀ᵐ x ∂μ, OrbitBound T B x) :
    NoDecay (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT) :=
  noDecay_of_period (Nat.factorial_pos B) (koopman_period_of_orbitBound hT hb)

/-- The literal positive-limsup statement for uniformly bounded finite orbits. -/
theorem positiveLimsup_of_orbitBound (hT : MeasurePreserving T μ μ) {B : ℕ}
    (hb : ∀ᵐ x ∂μ, OrbitBound T B x) :
    PositiveLimsup (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := 2) ℂ T hT) :=
  noDecay_iff_positiveLimsup.mp (noDecay_of_orbitBound hT hb)

end IET

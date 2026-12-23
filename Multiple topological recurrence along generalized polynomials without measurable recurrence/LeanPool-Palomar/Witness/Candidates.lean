module
public import Witness.Affine

/-! Finite alternatives, including the unrestricted ideal factor. -/
@[expose] public section
noncomputable section
namespace Witness

theorem affine_floor {p : Phase} (hp : Affine p) : Fits Affine (fun n => ⌊p n⌋) := by
  obtain ⟨b,p,hp,rfl⟩ := hp
  let choice := fun (k : ℤ) (n : ℤ) => (k : ℝ) + (rnd (p n) : ℝ)
  let s := Set.Icc ⌊b-1⌋ ⌊b+1⌋
  refine ⟨choice '' s, (Set.finite_Icc _ _).image _, ?_, Near.always ?_⟩
  · rintro _ ⟨k, _, rfl⟩
    exact ⟨_,_, hp.round,rfl⟩
  · intro n
    let k := ⌊b + p n - (rnd (p n) : ℝ)⌋
    obtain ⟨h₁,h₂⟩ := rnd_bound (p n)
    have hk : k ∈ s := ⟨Int.floor_mono (by linarith), Int.floor_mono (by linarith)⟩
    refine ⟨choice k, ⟨k, hk, rfl⟩, ?_⟩
    simp [choice, k, Int.floor_sub_intCast]

theorem centered_floor {p : Phase} (hp : Centered p) {θ : ℝ} (h : 0 < θ) (h' : θ < 1) :
    Fits Centered (fun n => ⌊θ + p n⌋) := by
  refine ⟨{fun n => (rnd (p n) : ℝ)}, Set.finite_singleton _, ?_, ?_⟩
  · simpa using hp.round
  refine (Near.test hp (lt_min h (sub_pos.mpr h'))).mono ?_
  intro n hn
  obtain ⟨hl,hu⟩ := abs_lt.mp hn
  have h₁ := min_le_left θ (1-θ)
  have h₂ := min_le_right θ (1-θ)
  refine ⟨_,rfl,?_⟩
  exact congrArg Int.cast ((Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩ :
    ⌊θ + p n⌋ = rnd (p n)).symm)

theorem GP.fits {p : Time} (h : GP p) : Fits Affine (fun n => p n) := by
  induction h with
  | const z => exact .one (affine_const _)
  | var => exact .one Centered.var.affine
  | add _ _ hi hj => simpa using affine_linear.fits_add hi hj
  | neg _ hi => simpa using affine_linear.fits_neg hi
  | mul _ _ hi hj =>
    simpa using hi.pair hj (· * ·) (fun _ _ => affine_mul)
  | floor a p _ ih =>
    exact (affine_linear.fits_lin a p ih).bind (fun x => (⌊x⌋ : ℝ)) fun _ => affine_floor

theorem Admissible.fits {p : Time} (h : Admissible p) : Fits Centered (fun n => p n) := by
  induction h with
  | zero => simpa using Fits.one Centered.zero
  | var => exact .one Centered.var
  | add _ _ hi hj => simpa using centered_linear.fits_add hi hj
  | neg _ hi => simpa using centered_linear.fits_neg hi
  | ideal _ hj hi =>
    simpa using hi.pair hj.fits (· * ·) (fun _ _ => centered_right_mul)
  | floor θ h h' a p _ ih =>
    exact (centered_linear.fits_lin a p ih).bind (fun x => (⌊θ+x⌋ : ℝ))
      fun _ h₀ => centered_floor h₀ h h'

/-- We may pool all the lists, since we will seek simultaneous returns. -/
theorem finite_candidates {k : ℕ} (q : Fin k → Time) (hq : ∀ i, Admissible (q i)) :
    ∃ L : Set Time, L.Finite ∧ (∀ p ∈ L, IntegralCentered p) ∧
      Near (fun n => ∀ i, ∃ p ∈ L, p n = q i n) := by
  have h := fun i => (hq i).fits
  unfold Fits at h
  choose s hs ht hu using h
  let R := fun (p : Phase) (n : ℤ) => rnd (p n)
  refine ⟨R '' (⋃ i, s i), (Set.finite_iUnion hs).image _, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hp
    exact (ht i p hi).round
  · have a := Near.all (Set.finite_univ (α := Fin k))
      (P := fun i n => ∃ p ∈ s i, p n = (q i n : ℝ)) (fun i _ => hu i)
    refine a.mono ?_
    intro n hn i
    obtain ⟨p,hp,hpn⟩ := hn i trivial
    exact ⟨R p, ⟨p, Set.mem_iUnion.mpr ⟨i,hp⟩, rfl⟩, (congrArg rnd hpn).trans (rnd_int _)⟩

end Witness

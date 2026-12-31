module

public import PMix.Terminal

/-! # Uniform one-frequency bounds from the suffix cascade -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tower MeasureTheory Filter Real Finset
open scoped Classical Topology
namespace PMix.Cascade

variable {k : ℕ} {H : ℕ → Row k} {η ρ c C β : ℝ} {S : Set ℝ}
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p N L : ℕ}


theorem single_crossing {x : ℝ} (hη : 0 < η) (hr : 0 < ρ) (hL : 1 ≤ ρ * L)
    (hle : L ≤ N-p) (hlow : weight (fault H (η/2) x) (N-L) N < ρ * L / 2)
    (hhigh : ρ * ↑(N-p) ≤ weight (fault H (η/2) x) p N) :
    ∃ m : ℕ, L < m ∧ p+m ≤ N ∧ Slice H η ρ N m x 0 := by
  obtain ⟨m,hm,hp,hthin,hf⟩ := crossing _ hr hL hle hlow hhigh
  refine ⟨m,hm,hp,by rwa [sub_zero],?_⟩
  apply le_trans _ (show weight (fault H (η/2) x) (N-m) (N-m/2) ≤
      weight (fault H (η/2/2) x) (N-m) (N-m/2) from ?_)
  · linarith only [hf,mul_nonneg hr.le (Nat.cast_nonneg m)]
  unfold weight violations
  apply Nat.cast_le.mpr
  apply card_le_card
  intro i hi
  obtain ⟨ht,hi⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨ht,fun z hz ↦
    (half_le_self (by positivity : 0 ≤ η/2)).trans_lt (hi z hz)⟩

theorem Pinched.uniform (hp : Pinched H η ρ β) (c C : ℝ) :
    ∀ᶠ m : ℕ in atTop, ∀ p : ℕ, ∀ ν : Measure ℝ, ∀ [IsFiniteMeasure ν],
      GridEstimate ν H p (η/2/2) β c C → ∀ N ≥ p+m,
      ν.real {x | Slice H η ρ N m x 0} ≤ exp (-(c*ρ/4)*m)*C := by
  filter_upwards [hp] with m hm
  intro p ν _ g N hN
  rw [show -(c*ρ/4)*m = -c*(ρ*m/4) by ring]
  refine g.small (s:=N-m) (j:=N-m/2) (by omega) (by omega)
    (measurable_slice measurable_id measurable_const _ _ _ _ _) ?_ (fun _ hx ↦ hx.2)
  intro x hx y hy
  have he := hm N (by omega) _ _ hx.1 hy.1
  rwa [sub_sub_sub_cancel_right] at he

end PMix.Cascade

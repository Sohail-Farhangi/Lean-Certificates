module
public import Katznelson.ProbeBatch

/-! Avoiding an entire finite family of rare patterns of arbitrary, prescribed addresses. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {Y : Type} [Fintype Y] [DecidableEq Y]

theorem clear_sq {a b n v w : ℕ} (hn : 0 < n) (hv : 2*v ≤ w)
    (h : a^2 * n^w ≤ b^2) : a * n^v ≤ b := by
  have he : (a * n^v)^2 ≤ b^2 := by
    rw [mul_pow,← pow_mul,mul_comm v]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hv)).trans h
  exact le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (Nat.zero_le _) he

structure Trial (q : Axis r m → ℕ) (Y : Type) (k : ℕ) where
  high : Fin k → Grid q
  site : Fin k → Y

def Low {q : Axis r m → ℕ} (R : ℕ) (x : Grid q) : Prop :=
  ∀ i, ‖array x i‖ ≤ R

variable {k : ℕ} {Λ : Type} [Fintype Λ]

def Bad (R : ℕ) (p : Λ → Trial q Y k) (u : Y → Grid q) :=
  ∃ l, Function.Injective (p l).site ∧ ∀ i, Low R ((p l).high i + u ((p l).site i))

theorem patterns (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {v : ℕ} (hN : 0 < N) (hv : 2*v ≤ k*r)
    (p : Λ → Trial q Y k) (A : Finset (Y → Grid q))
    (ha : ∀ u ∈ A, Bad R p u) :
    A.card * N^v ≤ Fintype.card Λ * Fintype.card (Y → Grid q) := by
  classical
  let D (l : Λ) := univ.filter fun u : Y → Grid q => Function.Injective (p l).site ∧
    ∀ i, Low R ((p l).high i + u ((p l).site i))
  apply Channels.covering _ D
  · intro u hu
    obtain ⟨l,hl⟩ := ha u hu
    exact ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  intro l
  by_cases hi : Function.Injective (p l).site
  · apply clear_sq hN hv
    simpa only [Fintype.card_fin] using masks hn hq hM (p l).high (p l).site hi (D l)
      (fun _ hu => (mem_filter.mp hu).2.2)
  simp [D,hi]

end Katznelson.Probes
end

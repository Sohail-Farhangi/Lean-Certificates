module
public import Glasner.Clock
public import Glasner.Join

/-! One step: lift all prescribed old powers together, adding an entire Bohr test for the first power. -/
@[expose] public section
noncomputable section
namespace Katznelson.Glasner
open Spin Tower FiniteRotation Sphere

structure Bridge (L m d : ℕ) (δ η : ℝ) where
  n : ℕ
  order : 2 ≤ n
  S : Set ℤ
  bound : ∀ t ∈ S, |(t:ℝ)| ≤ n
  test : UniformTest d η S
  P : Spin → Spin
  cont : Continuous P
  old : ∀ t : ℤ, |(t:ℝ)| ≤ L → ∀ z, dist (P (twist n t * z)) (twist m t * P z) ≤ δ
  fresh : ∀ t ∈ S, ∀ z, dist (P (twist n t * z)) (twist m 1 * P z) ≤ δ

theorem bridge {L m : ℕ} (hL : 0 < L) (hm : 2 ≤ m) (d : ℕ)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : Nonempty (Bridge L m d δ η) := by
  obtain ⟨A,hA⟩ := smooth hm hδ
  have hs := A.order
  have hp : 0 < A.s := by omega
  obtain ⟨V⟩ := signal (mul_pos hp hL) hs d A.pos hη
  obtain ⟨H,hH,ho,hn⟩ := clock V hs (dvd_mul_right _ _)
  obtain ⟨P,hP,he⟩ := glue hA hH
  have h (t a : ℤ) (ht : ∀ x, dist (H (t • root V.N + x)) (twist A.s a * H x) < A.tol)
      (z : Spin) : dist (P (twist V.N t * z)) (twist m a * P z) ≤ δ := by
    obtain ⟨x,rfl⟩ := flatten_onto z
    rw [twist,← flatten_shift,he,he]
    apply A.ok _ _ _ _ _ (peaked _) (peaked _)
    · intro i
      change |weights x i - weights x i| ≤ _
      simpa using A.pos.le
    intro i _ _
    cases i
    · exact (ht _).le
    exact (ht _).le
  have hle : A.s ≤ V.N := Nat.le_of_dvd V.pos (dvd_trans (dvd_mul_right _ _) V.divides)
  refine ⟨⟨V.N,hs.trans hle,V.S,fun t ht => (V.legal t ht).2.2.le,
    V.tests,P,hP,fun t ht => h t t (ho t ?_),fun t ht => h t 1 (hn t ht)⟩⟩
  exact ht.trans (by exact_mod_cast Nat.le_mul_of_pos_left L hp)

end Katznelson.Glasner
end

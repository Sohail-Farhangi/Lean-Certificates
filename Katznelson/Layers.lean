module
public import Katznelson.Pulse

/-! Parameter choice and the exact list of local estimates needed to
produce the rotation map. The auxiliary scale precedes the axis count. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
variable {m n : ℕ} {κ : ℝ}

structure Outer (m : ℕ) (κ : ℝ) where
  top : Blender Bool m κ
  mid : Blender Label top.s top.tol
  S : Scale mid.tol

structure Inner (O : Outer m κ) (n : ℕ) where
  core : Blender (Fin n → Label) O.mid.s O.mid.tol
  T : Scale core.tol

theorem outer_exists (hm : 2 ≤ m) (hk : 0 < κ) : Nonempty (Outer m κ) := by
  obtain ⟨U⟩ := blender Bool hm hk
  obtain ⟨V⟩ := blender Label U.order U.pos
  obtain ⟨S⟩ := scale_exists V.pos
  exact ⟨⟨U,V,S⟩⟩

theorem inner_exists (O : Outer m κ) (n : ℕ) : Nonempty (Inner O n) := by
  obtain ⟨V⟩ := blender (Fin n → Label) O.mid.order O.mid.pos
  obtain ⟨S⟩ := scale_exists V.pos
  exact ⟨⟨V,S⟩⟩

variable {O : Outer m κ}

def Inner.D (I : Inner O n) := max I.T.P O.S.P + 1

structure Layers {X : Type} (I : Inner O n) (edge : X → X → Move n → Prop) where
  level : X → ℝ
  low : ∀ x, 0 ≤ level x
  high : ∀ x, level x ≤ n
  slow : ∀ x y a, edge x y a → |level y-level x| ≤ speed O.top.tol
  height : ℕ → X → Fin n → ℝ
  aux : ℕ → X → ℝ
  raw : ℕ → X → (Fin n → ℤ) → Spin
  prev : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    |level x-k| < 1 → |level y-k| < 1 →
    ∀ i, Tracks I.T.P I.T.ν (height k x i) (height k y i) (early a k i)
  now : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    Tracks O.S.P O.S.ν (aux k x) (aux k y) (current a k)
  after : ∀ x y a, edge x y a → ∀ k : ℕ, k ≤ n →
    |level x-k| < 1 → |level y-k| < 1 →
    ∀ d d', (∀ i, |d i| ≤ (I.D:ℤ)) → (∀ i, |d' i| ≤ (I.D:ℤ)) →
      (∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) →
      dist (raw k y d') (twist I.core.s (later a k) * raw k x d) ≤ I.core.tol

variable {I : Inner O n}

theorem Inner.combine_bound (k : ℕ) {d : Fin n → ℤ} {c : ℤ}
    (hd : Bounded I.T.P d) (hc : |c| ≤ (O.S.P:ℤ)+1) (i : Fin n) :
    |combine k c d i| ≤ (I.D:ℤ) := by
  unfold combine D
  have hu := hd i
  split_ifs
  · omega
  · omega
  · rw [abs_zero]; positivity

end Katznelson.FiniteRotation
end

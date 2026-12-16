module
public import Katznelson.Dial

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Spin

/-- Lemma 7.1, including both divisibilities and the exact finite
index window. We prove the estimate for every integral phase label. -/
theorem interpolation_circle {m : ℕ} (hm : 2 ≤ m) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (s B : ℕ) (c : ℝ) (I : wheel B → Tape B → Spin), 2 ≤ s ∧ m ∣ s ∧
      0 < B ∧ m ∣ B ∧ 0 < c ∧ c < 1/4 ∧
      ∀ (x y : ℝ) (Z Z' : Tape B) (e k : ℤ), |e| ≤ 1 → |y-x-(e:ℝ)| < c →
        (∀ i : ℤ, ∀ h : |i| ≤ (B:ℤ)+2, ∀ h' : |i-e| ≤ (B:ℤ)+2,
          dist (Z' ⟨i-e,h'⟩) (twist s k * Z ⟨i,h⟩) < c) →
        dist (I (dial B y) Z') (twist m k * I (dial B x) Z) < ρ := by
  obtain ⟨A,ha⟩ := blender_multiple Label hm (half_pos hρ)
  obtain ⟨B,S,hB,hdiv,hP⟩ := dial_parameters hm A.pos
  choose t ht using dial_onto B
  let read (x : ℝ) (Z : Tape B) (b : Label) := Z ⟨pivot B x b,pivot_small hB x b⟩
  let I (x : wheel B) (Z : Tape B) := A.g (mask S.P (t x)) (read (t x) Z)
  refine ⟨A.s,B,S.ν,I,A.order,ha,hB,hdiv,S.hn,by linarith [S.small],?_⟩
  intro x y Z Z' e k he hxy hc
  let X := t (dial B x)
  let Y := t (dial B y)
  have h : Tracks S.P S.ν X Y e := by rw [hP]; exact tracked_lifts hxy (ht _) (ht _)
  apply lt_of_le_of_lt (A.ok k _ _ _ _ (mask_peak _ _) (mask_peak _ _) (S.weight he h) ?_)
    (half_lt_self hρ)
  intro b hx hy
  have e' := pivot_shift S hP he h hx hy
  have hv : |pivot B X b-e| ≤ (B:ℤ)+2 := e' ▸ pivot_small hB Y b
  have hh := hc _ (pivot_small hB X b) hv
  have heq : read Y Z' b = Z' ⟨pivot B X b-e,hv⟩ := congrArg Z' (Subtype.ext e')
  change dist (read Y Z' b) (twist A.s k * read X Z b) ≤ A.tol
  rw [heq]
  exact hh.le.trans (by linarith [S.hn,S.fine])

end Katznelson.FiniteRotation
end

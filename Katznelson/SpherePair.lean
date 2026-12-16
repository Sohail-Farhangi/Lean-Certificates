module
public import Katznelson.Sphere
public import Katznelson.FiniteInput

/-! Unit quaternions give the ordinary Euclidean chord distance on the unit sphere in two complex coordinates. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set


open Spin UnitVector
open scoped Quaternion

def coords (q : Spin) := (z q,w q)

theorem coords_metric (p q : Spin) :
    dist p q = Real.sqrt (‖z p - z q‖^2 + ‖w p - w q‖^2) := by
  have he : p.val - q.val = joinQ (z p - z q) (w p - w q) := by
    ext <;> simp [joinQ,z,w]
  rw [Subtype.dist_eq,dist_eq_norm,he,← joinQ_norm,Real.sqrt_sq (norm_nonneg _)]

theorem cyclic_complex {d m : ℕ} (hd : 0 < d) (hm : 2 ≤ m) :
    ∃ s : ℕ, m ∣ s ∧ (∃ r : ℕ, 0 < r ∧ s = m^r) ∧
      ((∃ e : ℕ, m = 2^e) → ∃ e : ℕ, s = 2^e) ∧
      ∃ f : CS d → ℂ × ℂ, Continuous f ∧ (∀ x, ‖(f x).1‖^2 + ‖(f x).2‖^2 = 1) ∧
        ∀ x, f (turn (root s) x) = ch 1 (root m) • f x := by
  obtain ⟨s,h,⟨r,hr,he⟩,u,hu,ht⟩ := Sphere.cyclic_sphere hd hm
  refine ⟨s,h,⟨r,hr,he⟩,?_,fun x => coords (u x),
    (z_cont.comp hu).prodMk (w_cont.comp hu),fun x => unit _,?_⟩
  · rintro ⟨t,ht⟩
    exact ⟨t*r,by rw [he,ht,pow_mul]⟩
  intro x
  dsimp only
  rw [ht,coords,coords,z_rot,w_rot]
  rfl


/-- Finite rotation variant of Lemma 6.1, with the Euclidean norm written out and the sup norm
on the product of d circles. -/
theorem rotations_complex {m d : ℕ} (hm : 2 ≤ m) {η δ : ℝ} (hη : 0 < η) (hδ : 0 < δ) :
    ∃ Q : ℕ, 2 ≤ Q ∧ ∃ (E : Set (ZMod Q)) (f : ZMod Q → ℂ × ℂ),
      0 ∉ E ∧ (∀ x, ‖(f x).1‖^2 + ‖(f x).2‖^2 = 1) ∧
      (∀ γ : ZMod Q →+ (Fin d → Torus), ∃ e ∈ E, ‖γ e‖ < η) ∧
      ∀ e ∈ E, ∀ x, Real.sqrt
        (‖(f (x+e)).1 - ch 1 (root m) * (f x).1‖^2 +
          ‖(f (x+e)).2 - ch 1 (root m) * (f x).2‖^2) < δ := by
  obtain ⟨Q,hQ,E,u,h0,hg,h⟩ := FiniteRotation.finite_rotations (d := d) hm hη hδ
  refine ⟨Q,hQ,E,fun x => coords (u x),h0,fun x => unit _,hg,?_⟩
  intro e he x
  have ht := h e he x
  rw [coords_metric,z_rot,w_rot] at ht
  exact ht

end Katznelson.Paper
end

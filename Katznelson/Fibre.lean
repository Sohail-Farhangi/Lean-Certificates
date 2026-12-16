module
public import Katznelson.Resample
public import Katznelson.Band

/-! A conditional small-ball estimate by finite double counting. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
open Finset

variable {Λ ι : Type} [Fintype ι]

theorem resample_bound (e : ι ↪ Λ) (f : (Λ → Bool) → ℝ) (R : ℕ)
    (hf : ∀ z, Rises (fun s => f (put e z s)))
    (A B : Finset (Λ → Bool)) (ha : ∀ z ∈ A, |f z| ≤ R)
    (hb : ∀ z ∈ A, ∀ s : Finset ι, put e z s ∈ B) :
    A.card * 2^Fintype.card ι ≤
      B.card * ((4*R+1) * (Fintype.card ι).choose (Fintype.card ι/2)) := by
  classical
  let C (z : Λ → Bool) := univ.filter (fun s : Finset ι => |f (put e z s)| ≤ R)
  have hc (z) : (C z).card ≤ (4*R+1) * (Fintype.card ι).choose (Fintype.card ι/2) :=
    rise_count (hf z) R (C z) (fun s h => (mem_filter.mp h).2)
  let D := B.biUnion fun z => (C z).image fun s => (z,s)
  have hu : (A ×ˢ (univ : Finset (Finset ι))).card ≤ D.card := by
    refine card_le_card_of_injOn (exchange e) ?_ (exchange_inj _).injOn
    rintro ⟨z,s⟩ h
    have hz := (mem_product.mp h).1
    refine mem_biUnion.mpr ⟨put e z s,hb z hz s,mem_image.mpr ⟨readBits e z,?_,rfl⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,by rw [restore]; exact ha z hz⟩
  rw [card_product,card_univ,Fintype.card_finset] at hu
  apply hu.trans
  unfold D
  apply card_biUnion_le.trans
  apply (sum_le_sum (fun z (_ : z ∈ B) => card_image_le.trans (hc z))).trans
  simp

theorem resample_save {N R B A k : ℕ} (hn : (4*R+1)^2 * N ≤ k/2+1)
    (ha : A * 2^k ≤ B * ((4*R+1)*k.choose (k/2))) :
    A^2 * N ≤ B^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (2^k)^2 by positivity)
  calc
    _ = (A*2^k)^2*N := by ring
    _ ≤ (B*((4*R+1)*k.choose (k/2)))^2*N :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left ha _)
    _ = B^2*((4*R+1)^2*N*k.choose (k/2)^2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hn).trans (middle k))

end Katznelson.FiniteRotation
end

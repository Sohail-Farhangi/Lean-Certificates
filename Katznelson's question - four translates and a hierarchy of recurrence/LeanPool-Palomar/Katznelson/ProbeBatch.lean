module
public import Katznelson.ProbeGrid

/-! One count covers both the fixed-mask and the fixed-address rarity requirements. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {X ι : Type} [AddCommGroup X] [Fintype X] [Fintype ι]

theorem batch (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (f : X → ι → Grid q)
    (lift : ∀ u : ι → Grid q, ∃ s, ∀ x i, f (x+s) i = f x i + u i)
    (A : Finset X) (ha : ∀ x ∈ A, ∀ i t, ‖array (f x i) t‖ ≤ R) :
    A.card ^ 2 * N^(Fintype.card ι * r) ≤ (Fintype.card X)^2 := by
  classical
  let u (b : Bits (ι × Fin r) m) (i : ι) :=
    flip q (fun tj => b ((i,tj.1),tj.2))
  choose s hs using fun b => lift (u b)
  refine shift_bound A s _ ?_
  intro x D hD
  let v (k : ι × Fin r) (j : Point m) := gap (f x k.1 (k.2,j))
  let z (k : ι × Fin r) (j : Point m) := signal (f x k.1 (k.2,j))
  rw [show Fintype.card ι * r = Fintype.card (ι × Fin r) by simp]
  apply bits_bound hn v z (fun k j => gap_norm (hq (k.2,j)) hM _) D
  intro b hb k
  have h := ha _ (hD b hb) k.1 k.2
  rw [hs] at h
  unfold u at h
  rw [perturbed] at h
  exact h

theorem masks {Y : Type} [Fintype Y] [DecidableEq Y] (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (x : ι → Grid q) (y : ι → Y) (hy : Function.Injective y)
    (A : Finset (Y → Grid q))
    (ha : ∀ a ∈ A, ∀ i t, ‖array (x i + a (y i)) t‖ ≤ R) :
    A.card ^ 2 * N^(Fintype.card ι * r) ≤ (Fintype.card (Y → Grid q))^2 := by
  classical
  refine batch (X := Y → Grid q) (ι := ι) hn hq hM (fun a i => x i + a (y i)) ?_ A ha
  intro u
  exact ⟨Function.extend y u (fun _ => 0), fun a i => by
    simp only [Pi.add_apply,hy.extend_apply,add_assoc]⟩

theorem addresses (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (a : Grid q) (A : Finset (Grid q))
    (ha : ∀ x ∈ A, ∀ t, ‖array (x+a) t‖ ≤ R) :
    A.card ^ 2 * N^r ≤ (Fintype.card (Grid q))^2 := by
  have h := batch (X := Grid q) hn hq hM (fun x (_ : Unit) => x+a) (fun u =>
    ⟨u (),fun x i => by cases i; abel⟩) A (fun x hx _ => ha x hx)
  simpa using h

end Katznelson.Probes
end

module
public import Katznelson.ProbeBlocks

/-! Choosing one array with both pointwise bounds and a family of walk exclusions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m R N r M : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {Y : Type} [Fintype Y] [DecidableEq Y]

variable {k v : ℕ} [AddCommGroup Y] {Λ : Type} [Fintype Λ]

def Rare (D R : ℕ) (u : Y → Grid q) :=
  (∀ x (A : Finset Y), (∀ y ∈ A, Low R (x + u y)) → A.card * D ≤ Fintype.card Y) ∧
  ∀ y (A : Finset (Grid q)), (∀ x ∈ A, Low R (x + u y)) →
    A.card * D ≤ Fintype.card (Grid q)

theorem pick (hn : (4*R+1)^2 * N ≤ m / 2 + 1)
    (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hN : 0 < N) (hk : 0 < k) (hv : 2*v ≤ r)
    (hd : k*N^v ≤ Fintype.card Y) (p : Λ → Trial q Y k)
    (hsize : Fintype.card Λ + Fintype.card (Grid q)*Fintype.card Y*(k*N^v)^k <
      N^(k*(r/2))) :
    ∃ u, Rare (N^v) R u ∧ ¬ Bad R p u := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k*N^v)) ≤ Fintype.card Y by simpa)
  let W := Sum.elim p (sample q k e)
  obtain ⟨u,hu⟩ : ∃ u, ¬Bad R W u := by
    by_contra! h
    have he := patterns hn hq hM hN (show 2*(k*(r/2)) ≤ k*r by
      rw [mul_left_comm]; exact Nat.mul_le_mul_left k (by omega)) W univ (fun u _ => h u)
    rw [card_univ,mul_comm] at he
    have hf := le_of_mul_le_mul_right he Fintype.card_pos
    apply hsize.not_ge
    simpa only [Sample,Fintype.card_sum,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,mul_assoc] using hf
  refine ⟨u,⟨?_,?_⟩,?_⟩
  · intro x A ha
    have hs : ¬ Bad R (sample q k e) u := by
      rintro ⟨l,hl⟩
      exact hu ⟨Sum.inr l,hl⟩
    have ha' := few e hs x A ha
    rw [mul_left_comm,mul_comm (Fintype.card Y)] at ha'
    exact le_of_mul_le_mul_left ha' hk
  · exact fun y A ha => clear_sq hN hv (addresses hn hq hM (u y) A ha)
  rintro ⟨l,hl⟩
  exact hu ⟨Sum.inl l,hl⟩

end Katznelson.Probes
end

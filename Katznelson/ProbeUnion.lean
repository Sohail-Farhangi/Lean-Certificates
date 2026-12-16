module
public import Katznelson.ProbeActive

/-! Pay for the union over every short correction, leaving a saving of one full power of N. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r W R J A N : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [AddCommGroup Y]
    {u : Y → Grid q} {a : Fin (N^6) → Y}

theorem small_union {Z : Type} [Fintype Z] (hN : 6 ≤ N)
    (f : Z → Grid q × Y)
    (h : ∀ b (B : Finset Z), (∀ z ∈ B, Low (R+1) ((f z).1 + u ((f z).2+b))) →
      B.card * N^(tax W) ≤ Fintype.card Z)
    (C : Finset Z) (hc : ∀ z ∈ C, Active R W u a (f z)) :
    C.card * N ≤ Fintype.card Z := by
  classical
  let D (v : Fin W → Symbol (Fin (N^6))) :=
    univ.filter fun z => Low (R+1) ((f z).1 + u ((f z).2+span (read v) a))
  have he : C.card * N^(tax W) ≤
      Fintype.card (Fin W → Symbol (Fin (N^6))) * Fintype.card Z := by
    apply covering _ D
    · intro z hz
      obtain ⟨v,hv,hw⟩ := hc z hz
      obtain ⟨w,rfl⟩ := short_word hv
      exact ⟨w,mem_filter.mpr ⟨mem_univ _,fun i => (hw i).trans (by simp)⟩⟩
    exact fun w => h _ _ (fun _ hz => (mem_filter.mp hz).2)
  have ht : Fintype.card (Fin W → Symbol (Fin (N^6))) ≤ N^(7*W) := by
    rw [Fintype.card_fun,Fintype.card_fin,pow_mul]
    exact Nat.pow_le_pow_left (sign_size (Fintype.card_fin _).le hN) W
  rw [tax,pow_succ,mul_left_comm] at he
  exact le_of_mul_le_mul_left (he.trans (Nat.mul_le_mul_right _ ht)) (by positivity)

end Katznelson.Probes
end

module
public import Katznelson.WeightedInk
public import Katznelson.Guide

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P : ℕ} (H : Rows n M s)

/-- Round just the starting weights and the weights on the reset row. -/
abbrev Digit (M : ℕ) := Fin (M+1)

def luminance (a : Digit M) : ℝ := a.val / (M : ℝ)

def replay (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M) :
    ℕ → Fin M → Digit M
  | 0 => w
  | t+1 => if ht : t < N then
      fun l => if l ∈ H.mark (a ⟨t,ht⟩) then r ⟨t,ht⟩ else replay w a r t l
    else w

abbrev Tape (N J U : ℕ) := H.Listing N J U × (Fin M → Digit M) × (Fin N → Digit M)

def kept (b : H.Tape N J U) :=
  (H.free b.1.2.1).filter fun l => luminance (b.2.1 l) = 1

def scaled (P : ℕ) (b : H.Tape N J U) (u : Fin J × Fin P) (l : Fin M) : ℂ :=
  (luminance (H.replay b.2.1 b.1.2.1 b.2.2 (b.1.2.2 u.1).1 l) : ℂ) * H.amplitude P b.1 u l

theorem replay_free (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M)
    {l : Fin M} (hl : l ∈ H.free a) (t : ℕ) : H.replay w a r t l = w l := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [replay]
    split
    · next ht =>
      have hn : l ∉ H.mark (a ⟨t,ht⟩) :=
        fun h => (mem_sdiff.mp hl).2 (mem_biUnion.mpr ⟨_,mem_univ _,h⟩)
      simpa [hn] using ih
    · rfl

def Suitable (P : ℕ) (b : H.Tape N J U) :=
  H.Readable P b.1 ∧ N ≤ (H.kept b).card

def Quiet (R : ℕ) (b : H.Tape N J U) (z : H.Seed P) :=
  ∀ u, ‖probe z (H.scan P b.1 u) (H.scaled P b u)‖ ≤ R

def Screen (N J U R : ℕ) (z : H.Seed P) :=
  ∀ b : H.Tape N J U, H.Suitable P b → ¬ H.Quiet R b z

theorem screen_exists {R K : ℕ} (hn : (4*R+1)^2*K ≤ N/2+1)
    (hcard : Fintype.card (H.Tape N J U) ^ 2 < K^(J*P)) :
    ∃ z : H.Seed P, H.Screen N J U R z := by
  let A (b : H.Tape N J U) := (univ : Finset (H.Seed P)).filter
    fun z => H.Suitable P b ∧ H.Quiet R b z
  have he (b : H.Tape N J U) :
      (A b).card ^ 2 * K^(J*P) ≤ (Fintype.card (H.Seed P))^2 := by
    by_cases hb : H.Suitable P b
    case neg => simp [A,hb]
    have hd : (4*R+1)^2*K ≤ (H.kept b).card/2 + 1 := by have := hb.2; omega
    have hf : Fresh (H.scan P b.1) (H.kept b) :=
      fun t u i j hi => hb.1 t u i j (mem_filter.mp hi).1
    have hu : ∀ u (l : H.kept b), ‖H.scaled P b u l‖ = 1 := by
      intro u l
      obtain ⟨hl,hw⟩ := mem_filter.mp l.property
      unfold scaled amplitude
      rw [H.replay_free _ _ _ hl,hw,Complex.ofReal_one,one_mul,H.unit]
    have hw := probe_saving_on _ (H.scaled P b) _ hd hf hu
      (A b) (fun _ ht => (mem_filter.mp ht).2.2)
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at hw
    convert hw using 2
    exact congrArg (fun v : Fintype (H.Seed P) => @Fintype.card (H.Seed P) v)
      (Subsingleton.elim _ _)
  obtain ⟨z,hz⟩ := avoid_all A hcard he
  exact ⟨z,fun b hb ht => hz b (mem_filter.mpr ⟨mem_univ _,hb,ht⟩)⟩

theorem counted_tape {b C : ℕ} (hb : 2 ≤ b) (hc : 4*C ≤ b) (hc' : 0 < C)
    (hn : 2*n ≤ b) (hu : 2*U+1 ≤ b) (hj : J = b^2) (hN : N = C*J)
    (hM : M = 4*N) (hP : 24*(30*n+14)*C < P) :
    Fintype.card (H.Tape N J U) ^ 2 < b^(J*P) := by
  have hb' : b ≤ J := by rw [hj]; nlinarith
  have hj' : J ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_left _ hc'
  have hm : M ≤ b^3 := by
    rw [hM,hN,hj,← mul_assoc,show b^3=b*b^2 by ring]
    exact Nat.mul_le_mul_right _ hc
  have he := H.sizeListing (by omega) (by omega) (hu.trans (by omega)) (by omega : N ≤ M)
    (by omega : J ≤ M)
  have hMM : M+1 ≤ M^2 := by nlinarith
  have he' : Fintype.card (H.Tape N J U) ≤ M^((30*n+14)*M) := by
    unfold Tape Digit
    rw [Fintype.card_prod,Fintype.card_prod (Fin M → Fin (M+1)) (Fin N → Fin (M+1))]
    have hd (k : ℕ) : Fintype.card (Fin k → Fin (M+1)) = (M+1)^k := by
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
    rw [hd,hd]
    apply (Nat.mul_le_mul he (Nat.mul_le_mul (Nat.pow_le_pow_left hMM M)
      (Nat.pow_le_pow_left hMM N))).trans
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    apply Nat.pow_le_pow_right (by omega)
    nlinarith
  apply lt_of_le_of_lt (Nat.pow_le_pow_left (he'.trans
    (Nat.pow_le_pow_left hm _)) 2)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_lt_pow_right hb
  rw [hM,hN]
  convert Nat.mul_lt_mul_of_pos_left hP (show 0 < J by omega) using 1
  ring

end Katznelson.FiniteRotation.Rows
end

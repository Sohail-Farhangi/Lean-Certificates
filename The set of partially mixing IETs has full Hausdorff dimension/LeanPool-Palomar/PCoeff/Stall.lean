module

public import PCoeff.Critical

/-! # Slow prefixes cannot precede a sufficiently long fast word -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

namespace Gauge
open Real
open scoped Classical
variable {ι : Type*} (G : Gauge ι) {p q : ℝ} {m n : ℕ}


def cut (w : Word ι n) (m : ℕ) (h : m ≤ n) : Word ι m :=
  fun a ↦ w ⟨a.val,by omega⟩

/-- A block which has no prefix paying the target rate plus the cost of
one join. -/
def stall (c : ℝ) (n : ℕ) : Set (Word ι n) :=
  {w | ∀ j : ℕ, 0 < j → ∀ hj : j ≤ n, G.roof j (cut w j hj) < c*j + G.d}

variable {c r : ℝ}

theorem head_stall (a : Word ι n) (b : Word ι m)
    (h : Fin.append a b ∈ G.stall c (n+m)) : a ∈ G.stall c n := by
  intro j hj hj'
  have hh := h j hj (by omega)
  have he : cut (Fin.append a b) j (by omega) = cut a j hj' := by
    funext i
    exact Fin.append_left a b ⟨i.val,by omega⟩
  rwa [he] at hh

theorem break_stall (a : Word ι n) (b : Word ι m) (hm : 0 < m)
    (hl : c*n + 2*G.d ≤ (r-c)*m) (hb : b ∈ G.long r m) :
    Fin.append a b ∉ G.stall c (n+m) := by
  intro h
  have hi := h (n+m) (by omega) le_rfl
  have he : cut (Fin.append a b) (n+m) le_rfl = Fin.append a b := rfl
  rw [he,Nat.cast_add] at hi
  have ha := (mul_nonneg (Nat.cast_nonneg _) G.zpos.le).trans (G.large n a)
  change r*m ≤ _ at hb
  linarith only [hl,hb,ha,hi,G.loss a b]

theorem breaker {X : Type*} {L : ℝ → Window ι X} (D : Data G L)
    (hc : c < G.rateCut) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, ∃ (m : ℕ) (F : Set (Word ι m)), ε ≤ G.mass F G.b ∧
      ∀ a : Word ι n, ∀ b ∈ F, Fin.append a b ∉ G.stall c (n+m) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hc
  obtain ⟨ε,he,h⟩ := G.frequent_rate D hr'
  refine ⟨ε,he,fun n ↦ ?_⟩
  obtain ⟨N,hN⟩ := exists_nat_gt ((c*n+2*G.d)/(r-c))
  obtain ⟨m,hm,hb⟩ := h (N+1)
  have hl := (div_lt_iff₀' (sub_pos.mpr hr)).mp
    (hN.trans_le (Nat.cast_le.mpr (by omega : N ≤ m)))
  exact ⟨m,G.long r m,hb,fun a b hf ↦ G.break_stall a b (by omega) hl.le hf⟩

end Gauge
end Pressure
end PMix.Fixed

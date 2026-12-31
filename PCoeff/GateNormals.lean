module

public import PCoeff.GateTips
public import PCoeff.GateEscape

/-! # Normal vectors determined without inspecting the random past -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable (F : ℕ → Square k) (J : Finset ℕ) {R : ℝ}


def normal (M : Square k) (z : Row k) : Row k :=
  if h : ∃ v, Slab M z v then h.choose else 0

theorem normal_ok [NeZero k] (hm : Nonneg M) (hs : 0 < size M) (z : Row k) :
    Slab M z (normal M z) := by
  rw [normal,dite_eq_left (slab hm hs z)]
  exact (slab hm hs z).choose_spec

def normals (B c : ℝ) (m n : ℕ) (M : Square k) :=
  (tips F B c m n).image (normal M)

theorem normals_bound (k : ℕ) (hb : 0 < B) {q : ℝ} (hq : 0 < q) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (F : ℕ → Square k) (m n : ℕ) (M : Square k),
      ((normals F B c m n M).card:ℝ) * exp (-q*m) ≤ K * exp (-(q/2)*m) := by
  obtain ⟨c,K,hc,hK,hr⟩ := tip_cost k hb hq
  exact ⟨c,K,hc,hK,fun F m n M ↦ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr card_image_le) (exp_pos _).le).trans (hr F m n)⟩

end PMix.Window.Gate

module
public import Katznelson.Bump
public import Katznelson.RouteProduct
public import Katznelson.GridSpan

/-! Exact finite addresses with two overlapping real charts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hub
open Set Filter Function Topology TopologicalSpace FiniteRotation Spin
open scoped Quaternion

variable {H : Type} [AddCommGroup H] [Fintype H]

def N (H : Type) [Fintype H] := Nat.card H

def name (z : ℝ) (g : H) (b : Bool) := slot (z*N H) b • g
def weight (z : ℝ) (n : ℕ) (b : Bool) := wt (z*n) b

theorem real_add (g : H) (b : Bool) {z w : ℝ} {m : ℤ}
    (he : w*N H = z*N H + m) :
    name w g b = name z g b + m • g ∧ weight w (N H) b = weight z (N H) b := by
  constructor
  · simp only [name,slot,he,add_sub_right_comm,round_add_intCast,add_smul]
  have h := wt_change (z*N H) (w*N H) b m
  rw [show w*N H-z*N H-(m:ℝ) = 0 by rw [he]; ring, abs_zero,mul_zero,abs_nonpos_iff,sub_eq_zero] at h
  exact h

def addr (g : H) (x : Torus) (b : Bool) := name (Spacer.lift x).choose g b
def level (n : ℕ) (x : Torus) (b : Bool) := weight (Spacer.lift x).choose n b

theorem peak (n : ℕ) (x : Torus) : Peaked (level n x) := wt_peak _

theorem lives (g : H) {x : Torus} {z : ℝ} (h : (z:Torus) = x) (b : Bool) :
    addr g x b = name z g b ∧ level (N H) x b = weight z (N H) b := by
  have he : (((Spacer.lift x).choose - z:ℝ):Torus) = 0 := by
    rw [AddCircle.coe_sub,(Spacer.lift x).choose_spec,h,sub_self]
  obtain ⟨m,hm⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he
  simp only [zsmul_eq_mul,mul_one] at hm
  have eq : (Spacer.lift x).choose * N H = z*N H + (↑(m*(N H:ℤ)):ℝ) := by
    push_cast
    rw [hm]
    ring
  have hk : (N H : ℤ) • g = 0 := by
    rw [natCast_zsmul,N,Nat.card_eq_fintype_card]; exact card_nsmul_eq_zero
  have hu := real_add g b eq
  rw [mul_smul,hk,smul_zero,add_zero] at hu
  exact hu

def token (d : Routing.Dial H) (u : H) : Torus := (((d.num u).val:ℝ)/N H:ℝ)

theorem moved (d : Routing.Dial H) (x : Torus) (u : H) (b : Bool) :
    addr d.base (x+token d u) b = addr d.base x b + u ∧
    level (N H) (x+token d u) b = level (N H) x b := by
  obtain ⟨z,rfl⟩ := Spacer.lift x
  have hp : (0:ℝ) < N H := by exact_mod_cast Nat.card_pos (α:=H)
  let w : ℝ := z + (d.num u).val / (N H:ℝ)
  have he : w*N H = z*N H + ((↑(d.num u).val:ℤ):ℝ) := by
    rw [Int.cast_natCast]
    exact (add_mul _ _ _).trans (congrArg _ (div_mul_cancel₀ _ hp.ne'))
  obtain ⟨h1,h2⟩ := lives d.base (z:=w) (x:=(z:Torus)+token d u) (AddCircle.coe_add _ _ _) b
  obtain ⟨h3,h4⟩ := lives d.base (z:=z) rfl b
  rw [h1,h2,h3,h4]
  simpa only [natCast_zsmul,d.hit] using real_add d.base b he

end Katznelson.Hub
end

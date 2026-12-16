module
public import Katznelson.RouteProduct

/-! Reading the structural digit after dropping seven low bits. Translation by a code difference realizes a prescribed change independent of the initial state. -/
@[expose] public section
noncomputable section
namespace Katznelson.Routing
open Finset Switches
open scoped ENNReal

namespace Dial
variable {G : Type} [AddCommGroup G] [Fintype G] (d : Dial G)

def read (z : ℤ) : G := (z/128) • d.base
def code (x : G) : ℤ := 128 * (d.num x).val
def width (G : Type) := 128 * (Nat.card G * 1000)

theorem bijective : Function.Bijective d.num := by
  have h : Function.Injective d.num := by
    intro x y he
    rw [← d.hit x,he,d.hit y]
  exact (Fintype.bijective_iff_injective_and_card d.num).mpr
    ⟨h,by rw [Fintype.card_fin,Nat.card_eq_fintype_card]⟩

theorem decode (x : G) : d.read (d.code x) = x := by
  rw [read,code,Int.mul_ediv_cancel_left _ (by decide : (128:ℤ) ≠ 0),natCast_zsmul,d.hit]

theorem move (a : ℤ) (x y : G) :
    d.read (a + (d.code y - d.code x)) = d.read a + (y-x) := by
  rw [read,code,code,← mul_sub,Int.add_mul_ediv_left _ _ (by decide : (128:ℤ) ≠ 0),add_smul,
    sub_smul,natCast_zsmul,natCast_zsmul,d.hit,d.hit,read]

theorem large : 2000 ≤ (width G : ℤ) := by
  have h := Nat.card_pos (α:=G)
  unfold width
  omega

theorem size {x y : G} (h : x ≠ y) :
    128 ≤ |d.code y-d.code x| ∧ 100*(|d.code y-d.code x|+1) < (width G:ℤ) := by
  have hn := Fin.val_ne_of_ne (d.bijective.injective.ne h)
  have := (d.num x).isLt
  have := (d.num y).isLt
  unfold code width
  rw [abs_eq_max_neg]
  omega

theorem code_shift (x : G) (r j : ℕ) (hr : r < 128) :
    d.read ((r:ℤ)+128*((d.num x).val+(Nat.card G:ℤ)*j)) = x := by
  have hh : (r:ℤ)/128 = 0 := Int.ediv_eq_zero_of_lt (by omega) (by omega)
  rw [read,Int.add_mul_ediv_left _ _ (by decide : (128:ℤ) ≠ 0),hh,zero_add,
    add_smul,mul_comm (Nat.card G : ℤ),mul_smul,natCast_zsmul,natCast_zsmul,
    natCast_zsmul,d.hit,Nat.card_eq_fintype_card,card_nsmul_eq_zero,smul_zero,add_zero]

end Dial

end Katznelson.Routing
end

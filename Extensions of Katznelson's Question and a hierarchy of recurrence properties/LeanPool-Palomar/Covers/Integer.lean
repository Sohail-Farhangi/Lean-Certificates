module
public import Covers.Cycles
public import Covers.AllTests

/-! Integer approximation of finite comparisons, with opposite orientations for the two answers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Gears Routing Loom

def sign {α : Type} [Neg α] (b : Bool) (a : α) := if b then -a else a

theorem sign_sign {α : Type} [InvolutiveNeg α] (b : Bool) (a : α) :
    sign b (sign b a) = a := by cases b <;> simp [sign]

theorem sign_sub {α : Type} [AddCommGroup α] (b : Bool) (a c : α) :
    sign b (a-c) = sign b a - sign b c := by
  unfold sign; split <;> abel

theorem sign_add {α : Type} [AddCommGroup α] (b : Bool) (a c : α) :
    sign b (a+c) = sign b a + sign b c := by
  unfold sign; split <;> abel

variable {S : Loom} {Y : Type} [PseudoMetricSpace Y] {f : S.Space → Y}
  {ε δ : ℝ} {i j : ℤ} {g h : Motion S.Space} {E : S.Engine}

structure Near (E : S.Engine) (f : S.Space → Y) (ε : ℝ) (i : ℤ) (g : Motion S.Space) : Prop where
  div : 11 ∣ i
  ideal : g ∈ S.moves
  close : Close f ε (E.T ^ i) g

theorem Near.neg (a : Near E f ε i g) : Near E f ε (-i) g⁻¹ := by
  refine ⟨dvd_neg.mpr a.div,?_,by rw [zpow_neg]; exact a.close.inv ((E.comm a.ideal).symm.zpow_left i)⟩
  obtain ⟨n,v,hv,he⟩ := a.ideal
  rw [← S.ray_eq hv] at he
  have h1 := S.ray_pow n v 0
  rw [zero_smul,pow_zero] at h1
  have he' : g⁻¹ = S.ray n (-v) := by
    rw [he]
    apply inv_eq_of_mul_eq_one_right
    rw [← S.ray_add,add_neg_cancel,h1]
  rw [he']
  exact S.ray_mem _ _

theorem Near.add (a : Near E f ε i g) (b : Near E f δ j h) :
    Near E f (ε+δ) (i+j) (g*h) := by
  refine ⟨dvd_add a.div b.div,?_,?_⟩
  · obtain ⟨n,v,hv,he⟩ := a.ideal
    obtain ⟨m,w,hw,he'⟩ := b.ideal
    have hs : FiniteAt (n+m) (v+w) := fun l hl => by
      rw [Pi.add_apply,hv _ (by omega),hw _ (by omega),add_zero]
    exact ⟨_,_,hs,by rw [he,he',S.turn_add hv hw hs]⟩
  rw [zpow_add]
  exact a.close.product b.close ((E.comm a.ideal).zpow_right j) (S.commute a.ideal b.ideal)

theorem Near.sub (a : Near E f ε i g) (b : Near E f δ j h) :
    Near E f (ε+δ) (i-j) (g*h⁻¹) := by rw [sub_eq_add_neg]; exact a.add b.neg

end Katznelson.Eleven
end

module
public import Katznelson.Frames
public import Katznelson.Remainder

/-! A two-column address space: a unit shift in the second column rotates the entire first output. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


structure Kit (M s : ℕ) where
  big : 16 ≤ M
  pos : 0 < s
  S : Scale (Rows.grain M)
  divides : s ∣ S.P
  large : M^2 < S.P
  size : S.P ≤ M^12

variable {M s : ℕ} (A : Kit M s)
namespace Kit

instance : NeZero A.S.P := ⟨A.S.hp.ne'⟩
abbrev Row := Fin 2 → ZMod A.S.P

def amp (i : Fin 2) (x : A.Row) : ℂ :=
  if i = 0 then signal (ZMod.castHom A.divides (ZMod s) (x 1)) else 1

def kick (i : Fin 2) : A.Row := fun j => (lead (some i) j : ℤ)

theorem phase (i j : Fin 2) (x : A.Row) :
    A.amp i (x+A.kick j) = ch (later (some j) i.val) (root s) * A.amp i x := by
  let _ : NeZero s := ⟨A.pos.ne'⟩
  fin_cases i <;> fin_cases j <;>
    simp [amp,kick,lead,later]
  let f := ZMod.castHom A.divides (ZMod s)
  change signal (f (x 1 + 1)) = ch 1 (root s) * signal (f (x 1))
  rw [map_add,map_one]
  simpa using signal_step (f (x 1)) 1

def H : Rows 2 M s where
  D := fun _ => A.Row
  add := fun _ => inferInstance
  fd := fun _ => inferInstance
  cheap := by
    intro l
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
    exact (Nat.pow_le_pow_left A.size 2).trans (by rw [← pow_mul])
  push := fun i _ => A.kick i
  K := Fin M × Fin 2 × A.Row
  fk := inferInstance
  key := fun i x d l => (l,i,fun j => if j.val ≤ i.val then x l j - (d j:ℤ) else 0)
  c := fun i x l => A.amp i (x l)
  unit := by intro i x l; unfold amp; split <;> simp [signal_unit]
  stable := by intro i x y d l h; rw [h]; exact ⟨rfl,rfl⟩
  translate := by
    intro i j x d d' h l
    refine Prod.ext rfl (Prod.ext rfl (funext fun a => ?_))
    dsimp only [Pi.add_apply]
    split
    · next h' => rw [h a h',Int.cast_add,kick]; abel
    · rfl
  phase := by
    intro i j x l
    simp only [Pi.add_apply,A.phase,sub_self,norm_zero]
    positivity
  p := fun _ _ => A.S.P
  large := fun _ _ => A.large
  addr := fun _ i => ⟨⟨fun x => x i,rfl⟩,fun _ _ => rfl⟩
  increment := fun _ _ _ => rfl
  read := by
    intro k i x y d d' l l' h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    obtain ⟨rfl,h⟩ := Prod.mk.inj h
    refine ⟨rfl,rfl,fun a ha => ?_⟩
    simpa only [ha,↓reduceIte] using! congrFun h a

end Kit

theorem kit_exists {M s : ℕ} (hM : 16 ≤ M) (hs : 0 < s) (h : s ≤ M) :
    Nonempty (Kit M s) := by
  have hm : 2 ≤ M := by omega
  have hp : 0 < (M:ℝ) := by positivity
  have hn : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by omega)
  have hs' : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have he : 16 ≤ (M:ℝ) := by exact_mod_cast hM
  let S : Scale (Rows.grain M) := {
    P := s*M^4
    hp := by positivity
    ν := Rows.grain M / 8
    hn := by unfold Rows.grain; positivity
    small := by
      have := div_le_self (show 0 ≤ 1/(M:ℝ) by positivity) hn
      exact div_le_div_of_nonneg_right (this.trans (div_le_self (by norm_num) hn)) (by norm_num)
    fine := by linarith
    long := by
      unfold Rows.grain
      push_cast
      field_simp
      nlinarith [mul_le_mul_of_nonneg_right hs' (show 0 ≤ (M:ℝ)^2 by positivity)]
  }
  refine ⟨⟨hM,hs,S,dvd_mul_right _ _,?_,?_⟩⟩
  · exact (Nat.pow_lt_pow_right hm (by decide : 2 < 4)).trans_le
      (Nat.le_mul_of_pos_left _ hs)
  · exact (Nat.mul_le_mul_right _ h).trans
      ((pow_succ' M 4).symm.le.trans (Nat.pow_le_pow_right (by omega) (by decide)))


end Katznelson.DualGraph
end

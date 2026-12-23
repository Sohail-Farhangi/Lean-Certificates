module
public import Witness.TowerExtension
/-! Tower coordinates normalized by the partial label. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Finset
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

abbrev Point (X : Type*) := X × ZMod 2

def view (j : ℕ) (p : Point X) : ℕ × ZMod 2 :=
  (B.level j p.1,p.2-C.label T j p.1)

def obs (j : ℕ) (p : Point X) := (B.level j p.1,p.2)

theorem obs_exhausts : Exhausts B.obs := B.exhausts.fiber

theorem label_from_level {j : ℕ} {x y : X} (he : B.level j x = B.level j y) :
    C.label T j x = C.label T j y := by
  apply sum_congr rfl
  intro i hi
  have h := congrArg (B.A (i+1)).back (B.lower (show i+1 ≤ j from mem_range.mp hi) he)
  rw [B.raw,B.raw] at h
  rw [Clock.word,Clock.word,Clock.digit,Clock.digit,h]

theorem sees {j k : ℕ} {p p' : Point X} (hk : k ≤ j)
    (he : B.view T j p = B.view T j p') : B.obs k p = B.obs k p' := by
  obtain ⟨hl,hf⟩ := Prod.mk.inj he
  rw [B.label_from_level T hl] at hf
  exact Prod.ext (B.lower hk hl) (sub_left_inj.mp hf)

theorem within {j : ℕ} {n : ZZ} {p : Point X} {b : ℕ} (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : b+1 < C.P j)
    (he : (b : ℤ) = B.level j p.1 + n.toAdd) :
    B.view T j ((B.system T).act n p) = (b,(B.view T j p).2) := by
  have h := local_motion (n := n) hp hs
    (by omega) (by omega)
  have hc := B.coc_of_eventually T (B.stabilized T h.2)
  apply Prod.ext
  · change B.level j (B.base.act n p.1) = b
    exact_mod_cast h.1.trans he.symm
  · change B.coc T n p.1 + p.2 - C.label T j (B.base.act n p.1) = p.2 - C.label T j p.1
    rw [hc,delta]
    abel

theorem next_view (j : ℕ) (p : Point X) :
    (B.view T (j+1) p).2 = (B.view T j p).2 - (T j).color (C.digit j p.1) := by
  simp only [view,Clock.label,sum_range_succ,Clock.word,sub_add_eq_sub_sub]

theorem unstack {j a i : ℕ} {x : X}
    (hi : i < C.radix j) (ha : a+1 < C.P j)
    (he : B.level (j+1) x = (B.E j).start (C.P j) i + a) :
    C.digit j x = i ∧ B.level j x = a := by
  let b := (B.A j).back a
  have hl : b < C.P j := (B.A j).back_lt (by omega)
  have hb : (B.A j).read b = a := (B.A j).right (by omega)
  have hr := (grid_bound hi hl).trans_eq (C.factor j)
  have h := B.put j _ hr (by rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb]; exact ha)
  rw [Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hl,
    Nat.add_zero] at h
  have hh := (B.A (j+1)).inj (C.bound (j+1) x) hr (he.trans h.symm)
  rw [Clock.digit,hh,Nat.mul_add_div (C.positive j),Nat.div_eq_of_lt hl,Nat.add_zero,
    level,← C.compatible (Nat.le_succ j) x,hh,Nat.mul_add_mod,Nat.mod_eq_of_lt hl,hb]
  exact ⟨rfl,rfl⟩

end Witness.Tower.Plan

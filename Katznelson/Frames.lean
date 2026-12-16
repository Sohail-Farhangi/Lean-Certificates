module
public import Katznelson.ChartTape

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ}

def grain (M : ℕ) : ℝ := 1 / M / M

/-- A weighted label can change at small cost precisely near zero amplitude. -/
def Coupled {α : Type} (a b : α) (x y δ : ℝ) : Prop :=
  |x-y| ≤ δ ∧ (a ≠ b → x ≤ δ ∧ y ≤ δ)

namespace Coupled
variable {α β : Type} {a b c : α} {x y z δ ε : ℝ}

theorem symm (h : Coupled a b x y δ) : Coupled b a y x δ :=
  ⟨by rw [abs_sub_comm]; exact h.1, fun t => (h.2 (Ne.symm t)).symm⟩

theorem mono (h : Coupled a b x y δ) (he : δ ≤ ε) : Coupled a b x y ε :=
  ⟨h.1.trans he,fun t => ⟨(h.2 t).1.trans he,(h.2 t).2.trans he⟩⟩

theorem map (h : Coupled a b x y δ) (g : α → β) : Coupled (g a) (g b) x y δ :=
  ⟨h.1,fun t => h.2 (fun he => t (congrArg g he))⟩

theorem trans (h : Coupled a b x y δ) (k : Coupled b c y z ε) :
    Coupled a c x z (δ+ε) := by
  refine ⟨(abs_sub_le x y z).trans (add_le_add h.1 k.1),fun t => ?_⟩
  have hx := abs_le.mp h.1
  have hy := abs_le.mp k.1
  by_cases he : a = b
  · have := k.2 (he ▸ t : b ≠ c)
    constructor <;> linarith
  have := h.2 he
  constructor <;> linarith

theorem scaled (h : Coupled a b x y δ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (u v : ℂ) (hu : ‖u‖ ≤ 4) (hv : ‖v‖ ≤ 4) (he : a = b → u = v) :
    ‖(x : ℂ)*u - (y : ℂ)*v‖ ≤ δ*8 := by
  by_cases hh : a = b
  · rw [he hh,← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul h.1 (hv.trans (by norm_num)) (norm_nonneg _) ((abs_nonneg _).trans h.1)
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hx,abs_of_nonneg hy]
  have ha := mul_le_mul (h.2 hh).1 hu (norm_nonneg _) (hx.trans (h.2 hh).1)
  have hb := mul_le_mul (h.2 hh).2 hv (norm_nonneg _) (hy.trans (h.2 hh).2)
  linarith

end Coupled

variable (H : Rows n M s)

structure Frame where
  v : Bool → H.V
  w : Bool → Fin M → ℝ
  bounds : ∀ b l, w b l ∈ Set.Icc (0:ℝ) 1
  cover : ∀ l, ∃ b, w b l = 1

def Main (x y : H.Frame) (i : Fin n) :=
  ∀ b, y.v b = x.v b + H.push i ∧ y.w b = x.w b

def Side (x y : H.Frame) :=
  ∃ r : Fin M, ∀ b l, l ≠ r →
    Coupled (x.v b l) (y.v b l) (x.w b l) (y.w b l) (grain M)

def Transit (x y : H.Frame) (a : Move n) : Prop :=
  match a with
  | some i => H.Main x y i
  | none => H.Side x y

theorem side_rev {x y : H.Frame} (h : H.Side x y) : H.Side y x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r, fun b l hl => (hr b l hl).symm⟩

def colour (z : H.Seed P) (i : Fin n) (v : H.V) (d : Fin n → ℤ) (q : Fin P) (l : Fin M) :=
  H.c i v l * entry z (H.key i v d l,q)

theorem colour_le (z : H.Seed P) (i : Fin n) (v : H.V) (d : Fin n → ℤ) (q : Fin P)
    (l : Fin M) : ‖H.colour z i v d q l‖ ≤ 4 := by
  rw [colour,norm_mul,H.unit,one_mul]
  exact entry_bound _ _

def signal (z : H.Seed P) (i : Fin n) (v : H.V) (w : Fin M → ℝ) (d : Fin n → ℤ) (q : Fin P) :=
  ∑ l, (w l : ℂ) * H.colour z i v d q l

def osc (z : H.Seed P) (i : Fin n) (x : H.Frame) (d : Fin n → ℤ) (q : Fin P × Bool) :=
  H.signal z i (x.v q.2) (x.w q.2) d q.1

end Katznelson.FiniteRotation.Rows
end

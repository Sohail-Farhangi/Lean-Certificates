module
public import Katznelson.Tensor

/-! Radial form of the cyclic sphere maps; the Euclidean radius is kept, even at zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Iris
open Set Topology Filter Function Spin
open scoped Quaternion

abbrev Four := Bool × Bool
abbrev Order := {m : ℕ // 2 ≤ m}

structure Blade (m : Order) where
  s : Order
  f : UnitVector Four → Spin
  cont : Continuous f
  rot : ∀ n x, f (UnitVector.turn (n • root s.val) x) = twist m.val n * f x

def blade (m : Order) : Blade m := Classical.choice (by
  obtain ⟨s,hs,_,f,hf,he⟩ := finite_sphere Four m.property
  exact ⟨⟨⟨s,hs⟩,f,hf,he⟩⟩)

def up (m : Order) := (blade m).s

def size (x : Four → ℂ) := ∑ i, ‖x i‖^2
def len (x : Four → ℂ) := Real.sqrt (size x)

theorem size_cont : Continuous size :=
  continuous_finsetSum _ fun _ _ => (continuous_apply _).norm.pow 2

theorem len_cont : Continuous len := size_cont.sqrt
theorem len_sq (x : Four → ℂ) : len x^2 = size x :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

def normal (x : Four → ℂ) (h : len x ≠ 0) : UnitVector Four :=
  ⟨fun i => x i / (len x:ℂ),by
    simp only [norm_div,Complex.norm_real,div_pow,Real.norm_eq_abs,sq_abs,
      ← Finset.sum_div,← show size x = ∑ i, ‖x i‖^2 from rfl,← len_sq]
    exact div_self (pow_ne_zero _ h)⟩

def extend (m : Order) (x : Four → ℂ) : ℍ := by
  classical
  exact if h : len x ≠ 0 then len x • ((blade m).f (normal x h)).val else 0

theorem extend_norm (m : Order) (x : Four → ℂ) : ‖extend m x‖ = len x := by
  unfold extend
  split
  · rw [norm_smul,Spin.norm,mul_one,Real.norm_of_nonneg (show 0 ≤ len x from Real.sqrt_nonneg _)]
  rename_i h
  rw [norm_zero,not_ne_iff.mp h]

theorem extend_cont (m : Order) : Continuous (extend m) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : len x = 0
  · have he : extend m x = 0 := norm_eq_zero.mp ((extend_norm m x).trans hx)
    rw [ContinuousAt,he,tendsto_zero_iff_norm_tendsto_zero]
    simp only [extend_norm]
    exact hx ▸ len_cont.tendsto x
  let U := {x : Four → ℂ | len x ≠ 0}
  have ho : IsOpen U := isOpen_ne_fun len_cont continuous_const
  apply ContinuousOn.continuousAt (s:=U) _ (ho.mem_nhds hx)
  rw [continuousOn_iff_continuous_domRestrict]
  let g (x : U) := normal x.val x.property
  have hc : Continuous (fun x : U => len x.val) := len_cont.comp continuous_subtype_val
  have hg : Continuous g := (continuous_pi fun i =>
    ((continuous_apply i).comp continuous_subtype_val).div
      (Complex.continuous_ofReal.comp hc)
      (fun x => Complex.ofReal_ne_zero.mpr x.property)).subtype_mk _
  have he : U.domRestrict (extend m) = fun x : U => len x.val • ((blade m).f (g x)).val := by
    ext x : 1
    exact dite_eq_left x.property
  rw [he]
  exact hc.smul (((blade m).cont.comp hg).subtype_val)

end Katznelson.Iris
end

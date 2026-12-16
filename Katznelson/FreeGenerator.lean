module
public import Katznelson.FreePhases

@[expose] public section
noncomputable section
namespace NilBohr.Alweiss
open Finset

variable {N : ℕ}

def Generator (a : Torus N) := DenseRange (fun n : ℤ => n • a)

def Free (a : Torus N) := ∀ w, rowValue a w = 0 → w = 0

theorem Free.mul {a : Torus N} (h : Free a) {q : ℕ} (hq : 0 < q) : Free (q • a) := by
  intro w hw
  have he : rowValue a (q • w) = 0 := by
    change ∑ i, ((q • w : Fin N → ℤ) i) • a i = 0
    rw [← hw]
    exact sum_congr rfl fun i _ =>
      (smul_assoc q (w i) (a i)).trans (smul_comm q (w i) (a i))
  have hz := h _ he
  funext j
  exact (mul_eq_zero.mp (show (q : ℤ) * w j = 0 by
    simpa using congrFun hz j)).resolve_left (by positivity)

theorem Generator.free {a : Torus N} (h : Generator a) : Free a := by
  intro w hw
  have hc : Continuous (rowHom w) := by
    change Continuous fun b : Torus N => ∑ i, w i • b i
    fun_prop
  have hz : ⇑(rowHom w) = (fun _ => 0) := by
    apply DenseRange.equalizer h hc continuous_const
    funext n
    change rowHom w (n • a) = 0
    rw [map_zsmul,show rowHom w a = 0 from hw,smul_zero]
  funext i
  by_contra hi
  have hn : (w i : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hi
  let p : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  let t := (1:ℝ)/2
  have hc' : p t ≠ 0 := by
    intro h0
    obtain ⟨z,hz⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp h0
    simp [t] at hz
    have : 2*z = (1:ℤ) := by exact_mod_cast (show 2*(z:ℝ) = 1 by linarith)
    omega
  let v : Torus N := fun j => if j = i then p (t / w i) else 0
  have hv : ∑ j, w j • v j = 0 := congrFun hz v
  simp [v] at hv
  rw [← map_zsmul,zsmul_eq_mul,mul_div_cancel₀ _ hn] at hv
  exact hc' hv

theorem lifts {a : Torus N} (h : Free a) :
    ∃ t : ℕ → ℝ, (torusPoint N t = a) ∧ IndependentTail emptyPrefix ⟨N,0,t⟩ := by
  let p : ℝ →+ UnitAddCircle := QuotientAddGroup.mk' _
  choose b hb using fun i => (show Function.Surjective p from QuotientAddGroup.mk_surjective) (a i)
  let t : ℕ → ℝ := fun j => if hj : j < N then b ⟨j,hj⟩ else 0
  have he (i : Fin N) : p (t i) = a i := by simp [t,hb]
  refine ⟨t,funext he,?_⟩
  intro w z hw j _ hj
  change (∑ i ∈ range N, (w i : ℝ) * t i) = ↑z at hw
  have hz : p (∑ i ∈ range N, (w i : ℝ) * t i) = 0 := by
    rw [hw]
    exact (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr ⟨z,by simp⟩
  rw [← Fin.sum_univ_eq_sum_range (fun i => (w i : ℝ) * t i)] at hz
  simp only [map_sum,← zsmul_eq_mul,map_zsmul,he] at hz
  exact congrFun (h (fun i : Fin N => w i) hz) ⟨j,hj⟩

end NilBohr.Alweiss
end

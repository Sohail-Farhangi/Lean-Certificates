module
public import Katznelson.UnitVector
public import Katznelson.Bridge

/-! Join a complex unit sphere to one circle. -/
@[expose] public section
noncomputable section
namespace Katznelson.Sphere
open UnitVector Finset

variable {d : ℕ}
abbrev Extra (d : ℕ) := Time × Torus × CS d

def extend (x : Extra d) : CS (d+1) := by
  refine ⟨Fin.cons (α := fun _ => ℂ) (ray x.1.val x.2.1)
    (fun i => (Real.sqrt (1-x.1.val) : ℂ) * x.2.2.val i),?_⟩
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,ray_norm,Real.sq_sqrt x.1.property.1,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,← mul_sum,x.2.2.property,Real.sq_sqrt (sub_nonneg.mpr x.1.property.2)]
  ring

@[simp] theorem extend_zero (x : Extra d) : (extend x).val 0 = ray x.1.val x.2.1 := by
  simp [extend]

@[simp] theorem extend_succ (x : Extra d) (i : Fin d) :
    (extend x).val i.succ = (Real.sqrt (1-x.1.val) : ℂ) * x.2.2.val i := by
  simp [extend]

theorem extend_cont (d : ℕ) : Continuous (@extend d) := by
  apply Continuous.subtype_mk (f := fun x => (extend x).val)
  apply continuous_pi
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [extend_zero]
    exact ray_cont continuous_fst.subtype_val continuous_snd.fst
  simp only [extend_succ]
  exact (Complex.continuous_ofReal.comp
    (((continuous_const (y := (1:ℝ))).sub continuous_fst.subtype_val).sqrt)).mul
    ((coord j).comp continuous_snd.snd)

theorem unitize (hd : 0 < d) (x : Fin d → ℂ) {r : ℝ} (hr : ∑ i, ‖x i‖^2 = r) :
    ∃ z : CS d, ∀ i, (Real.sqrt r:ℂ)*z.val i = x i := by
  have hn : 0 ≤ r := hr ▸ sum_nonneg (fun _ _ => sq_nonneg _)
  rcases eq_or_lt_of_le hn with h|h
  · refine ⟨axis hd,fun i => ?_⟩
    have he : ‖x i‖^2 ≤ r :=
      (single_le_sum (f := fun j => ‖x j‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hr.le
    have hx : x i = 0 := norm_eq_zero.mp (by nlinarith)
    rw [← h,Real.sqrt_zero,Complex.ofReal_zero,zero_mul,hx]
  let z : CS d := ⟨fun i => x i / (Real.sqrt r:ℂ),by
    simp only [norm_div,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _),
      div_pow,Real.sq_sqrt h.le,← sum_div,hr,div_self h.ne']⟩
  exact ⟨z,fun i => mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr h).ne')⟩

theorem extend_surj (hd : 0 < d) : Function.Surjective (@extend d) := by
  intro z
  obtain ⟨a,ha⟩ := polar (z.val 0)
  have hz := z.property
  rw [Fin.sum_univ_succ] at hz
  have htail : ∑ i : Fin d, ‖z.val i.succ‖^2 = 1 - ‖z.val 0‖^2 := by linarith
  obtain ⟨u,hu⟩ := unitize hd (fun i => z.val i.succ) htail
  let t : Time := ⟨‖z.val 0‖^2,sq_nonneg _,by nlinarith [bound z 0,norm_nonneg (z.val 0)]⟩
  refine ⟨(t,a,u),?_⟩
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [extend_zero]; exact ha
  rw [extend_succ]; exact hu j

def turnExtra (a : Torus) (x : Extra d) : Extra d := (x.1,a+x.2.1,turn a x.2.2)

theorem extend_turn (a : Torus) (x : Extra d) :
    extend (turnExtra a x) = turn a (extend x) := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [turnExtra,turn,ray_shift]
  simp [turnExtra,turn]
  ring

end Katznelson.Sphere
end

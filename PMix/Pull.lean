module

public import PMix.Geometry
public import IET.Koopman
public import IET.Spectral
public import IET.Discrete

/-! # The pullback representation and forward transport of events -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Classical
namespace PMix.Motion

abbrev V := Lp ℂ 2 μ

variable {k : ℕ} (π : Equiv.Perm (Fin k)) {x : Fin k → ℝ}

def back (x : Fin k → ℝ) (t : ℝ) :=
    ∑ i, (dst π x i).indicator (fun y ↦ y - offset π x i) t

theorem back_meas (x : Fin k → ℝ) : Measurable (back π x) := by
  apply Finset.measurable_fun_sum
  intro i _
  exact (measurable_id.sub_const _).indicator measurableSet_Ico

theorem back_left (hx : Normalized x) :
    (back π x) ∘ (exchange π x) =ᵐ[μ] id := by
  filter_upwards [show ∀ᵐ t ∂μ, t ∈ Ico (0:ℝ) 1 from ae_restrict_mem measurableSet_Ico]
    with t ht
  rw [← src_cover hx] at ht
  obtain ⟨i,hi⟩ := mem_iUnion.mp ht
  have hd := exchange_mapsTo_dst π hx i hi
  rw [Function.comp_apply,back,Finset.sum_eq_single i,indicator_of_mem hd,
    exchange_apply π hx hi,add_sub_cancel_right,id]
  · intro j _ hji
    exact indicator_of_notMem (fun hj ↦ disjoint_left.mp (dst_disjoint π hx hji) hj hd) _
  simp

def unitary (hx : Normalized x) : V ≃ₗᵢ[ℂ] V :=
  LinearIsometryEquiv.ofSurjective (IET.pull (exchange_preserves π hx))
    (IET.pull_surjective _ (back_meas π x) (back_left π hx))

abbrev rep (hx : Normalized x) := IET.action (unitary π hx)

def step (j : ℕ) : IET.Time := Multiplicative.ofAdd (j:ℤ)

theorem rep_apply (hx : Normalized x) (j : ℕ) (f : V) :
    (rep π hx (step j) f : ℝ → ℂ) =ᵐ[μ] f ∘ (exchange π x)^[j] := by
  rw [rep,step,IET.action_nat]
  exact IET.koopman_pow_ae (exchange_preserves π hx) j f

def up (j : ℕ) : IET.Time := (step j)⁻¹

theorem up_eq (hx : Normalized x) (j : ℕ) (f g : V)
    (he : rep π hx (step j) g = f) : rep π hx (up j) f = g := by
  rw [← he,up,map_inv]
  exact (rep π hx (step j)).symm_apply_apply _

end PMix.Motion

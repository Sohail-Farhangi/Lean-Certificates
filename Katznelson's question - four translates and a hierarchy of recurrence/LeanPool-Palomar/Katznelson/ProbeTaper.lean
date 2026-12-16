module
public import Katznelson.ProbeStatus

/-! The capped minimum is stable under horizontal changes of the raw field and changes by at most one taper unit per generator. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s R L : ℕ} {q : Axis r m → ℕ}
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {u : Y → Grid q} {a : I → Y} {A J : ℕ}

variable {x x' : Grid q} {y y' : Y} {ε : ℝ}

theorem change (hJ : 0 < J) (hε : 0 ≤ ε)
    (h : ∀ v, ∃ w, charge A J u a x' y' w ≤ charge A J u a x y v + ε) :
    status A J u a x' y' - status A J u a x y ≤ ε := by
  rcases lt_or_eq_of_le (status_mem (A:=A) (J:=J) (a:=a) (u:=u) (x:=x) (y:=y)).2 with hl|he
  · obtain ⟨v,hv⟩ := realizes hl
    obtain ⟨w,hw⟩ := h v
    rw [hv,sub_le_iff_le_add']
    exact (status_le hJ w).trans hw
  rw [he]
  exact (sub_nonpos.mpr status_mem.2).trans hε

theorem vertical_cost (A : ℕ) (u : Y → Grid q) (a : I → Y) (x : Grid q) (y : Y)
    (hJ : 0 < J) (i : I) :
    |status A J u a x (y+a i) - status A J u a x y| ≤ 1/(J:ℝ) := by
  rw [abs_sub_le_iff]
  constructor
  · apply change hJ (by positivity)
    intro v
    refine ⟨v - Pi.single i 1,?_⟩
    have hl := length_sub v (Pi.single i 1)
    rw [length_single,Int.natAbs_one] at hl
    unfold charge
    rw [span_sub,span_single,one_zsmul,show y+a i+(span v a-a i)=y+span v a by abel,
      add_assoc _ _ (1/(J:ℝ)),← add_div]
    gcongr
    exact_mod_cast hl
  apply change hJ (by positivity)
  intro v
  refine ⟨v + Pi.single i 1,?_⟩
  have hl := length_add v (Pi.single i 1)
  rw [length_single,Int.natAbs_one] at hl
  unfold charge
  rw [span_add,span_single,one_zsmul,show y+(span v a+a i)=y+a i+span v a by abel,
    add_assoc _ _ (1/(J:ℝ)),← add_div]
  gcongr
  exact_mod_cast hl

theorem shift_cost (hJ : 0 < J) (hε : 0 ≤ ε)
    (he : ∀ z, |‖field A u x' z‖ - ‖field A u x z‖| ≤ ε) (a : I → Y) (y : Y) :
    |status A J u a x' y - status A J u a x y| ≤ ε := by
  rw [abs_sub_le_iff]
  constructor
  · apply change hJ hε
    intro v
    exact ⟨v,by unfold charge; linarith [(abs_sub_le_iff.mp (he (y+span v a))).1]⟩
  apply change hJ hε
  intro v
  exact ⟨v,by unfold charge; linarith [(abs_sub_le_iff.mp (he (y+span v a))).2]⟩

end Katznelson.Probes
end

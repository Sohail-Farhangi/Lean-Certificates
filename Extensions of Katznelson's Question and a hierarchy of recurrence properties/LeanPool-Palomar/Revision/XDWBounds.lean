module
public import Revision.XDWTests

/-! Extrema of the finite windows and the exact open-set test in (19.5). -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Window
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open ZeroCase Sampler NilBohr NilBohr.Alweiss NilBohr.Arithmetic Lifting.Averaging
variable {X : Set Ω} (C : ZeroCase.Record X)

theorem first :
    Tendsto (fun j => sInf (D C j)) atTop atTop := by
  refine tendsto_atTop_mono (f:=id) ?_ tendsto_id
  intro j
  exact le_csInf (bound C j).2 fun d hd => (Nat.le_succ j).trans (C.late (j+1) d hd).le

theorem last (j : ℕ) (d : ℕ) (hd : d ∈ D C j) :
    deviation C (d-1:ℤ) < err (j+1) := by
  obtain ⟨x,hx,h⟩ := (deviation_max C (d-1)).1
  rw [h]
  have hh := C.coord (j+1) d hd ⟨x,hx⟩ 0
  change dist (x (0 + (d - 1:ℤ))) (x 0) < _ at hh
  rwa [zero_add] at hh

theorem uniform :
    Tendsto (fun j => sSup ((fun d : ℕ => deviation C (d-1:ℤ)) '' D C j)) atTop (𝓝 0) := by
  apply squeeze_zero _ _ (err_small.comp (tendsto_add_atTop_nat 1))
  · intro j
    obtain ⟨d,hd⟩ := (bound C j).2
    obtain ⟨x,_,he⟩ := (deviation_max C (d-1)).1
    have hz : 0 ≤ deviation C (d-1) := dist_nonneg.trans he.ge
    exact hz.trans (le_csSup ((bound C j).1.image _).bddAbove ⟨d,hd,rfl⟩)
  intro j
  exact csSup_le ((bound C j).2.image _) (by
    rintro _ ⟨d,hd,rfl⟩
    exact (last C j d hd).le)

theorem exact_set :
    C.S = {t : ℕ | 0 < t ∧ deviation C (t-1:ℤ) < 1/4} := by
  ext t
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    obtain ⟨x,hx,he⟩ := (deviation_max C (t-1)).1
    rw [he]
    have hh := h _ (C.inv (-1) hx)
    change dist (x (t + (-1:ℤ))) (x (1+(-1))) < (1:ℝ)/4 at hh
    simpa only [sub_eq_add_neg,add_neg_cancel] using hh
  intro h x hx
  have ht := (deviation_max C (t-1)).2 x hx 1
  rw [show (1:ℤ)+(t-1:ℤ) = t by omega] at ht
  exact ht.trans_lt h

end Katznelson.ZeroCase.Window
end

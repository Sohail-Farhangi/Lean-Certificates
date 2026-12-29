module
public import Covers.Atlas
public import Katznelson.Hopf

/-! A uniform margin on the two quaternion inputs. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven.Charts
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion
open Eleven

open Tower Spin

abbrev Pair := Spin × Spin

def pass (A : Atlas) (i : Index) (x : Pair) :=
  min (A.f i (hopf x.1)) (A.h i (hopf x.2))

theorem pass_cont (A : Atlas) (i : Index) : Continuous (pass A i) :=
  ((A.cf i).comp (hopf_cont.comp continuous_fst)).min
    ((A.ch i).comp (hopf_cont.comp continuous_snd))

theorem uniform (A : Atlas) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ x : Pair, ∃ i, 3*τ < pass A i x := by
  let W (x : Pair) := Finset.univ.sup' Finset.univ_nonempty fun i => pass A i x
  have hw : Continuous W :=
    Continuous.finset_sup'_apply (f:=pass A) Finset.univ_nonempty (fun i _ => pass_cont A i)
  have hp (x : Pair) : 0 < W x := by
    obtain ⟨i,hi,hj⟩ := A.cover _ _ (hopf_unit x.1) (hopf_unit x.2)
    exact lt_of_lt_of_le (show 0 < pass A i x from lt_min hi hj)
      (Finset.le_sup' (fun j => pass A j x) (Finset.mem_univ i))
  obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hw.continuousOn
  refine ⟨W x / 4,by linarith [hp x],fun z => ?_⟩
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => pass A i z)
  have he : W x ≤ W z := hx (mem_univ z)
  exact ⟨i,by rw [← hi]; exact lt_of_lt_of_le (by linarith [hp x]) he⟩

def quarter := rot (root 4)

theorem back (q : Spin) : hopf (quarter⁻¹*q) = -hopf q := by
  have h := hopf_turn (quarter⁻¹*q)
  change hopf (quarter*(quarter⁻¹*q)) = _ at h
  rw [mul_inv_cancel_left] at h
  conv_rhs => rw [h,neg_neg]

end Katznelson.Eleven.Charts
end

module
public import Revision.XSDelta
public import Revision.GPlace

/-! The positive finite sets in (19.2)–(19.4). Reindex by one to retain the exact dimension and tolerance. -/
@[expose] public section
noncomputable section
namespace Katznelson.ZeroCase.Window
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open ZeroCase Sampler NilBohr NilBohr.Alweiss NilBohr.Arithmetic Lifting.Averaging
variable {X : Set Ω} (C : ZeroCase.Record X)

def D (j : ℕ) := C.D (j+1)

theorem bound (j : ℕ) : (D C j).Finite ∧ (D C j).Nonempty :=
  ⟨C.finite _,C.has _⟩

theorem rotation (j : ℕ) (β : Fin j → UnitAddCircle) :
    ∃ d ∈ D C j, ‖d • β‖ < (1/2:ℝ)^j := by
  obtain ⟨d,hd,ht⟩ := C.select j β (j+1)
  refine ⟨d,hd,?_⟩
  exact (pi_norm_lt_iff (by positivity : 0 < (1/2:ℝ)^j)).mpr fun i =>
    (ht le_rfl i).trans (by unfold err; rw [pow_succ]; nlinarith
      [show (0:ℝ) < (1/2:ℝ)^j by positivity])

theorem nil {W : Set ℕ} (hw : W ∈ arithmeticFilter) :
    ∀ᶠ j in atTop, (D C j ∩ W).Nonempty := by
  obtain ⟨m,hm,Q,ε,he,hq⟩ := mem_arithmeticFilter.mp hw
  let b := max m (Finset.univ.sup fun i => complexity (Q i))
  filter_upwards [eventually_ge_atTop b,err_small.eventually (gt_mem_nhds he)] with j hj hu
  have hb : b ≤ j+1+1 := by omega
  obtain ⟨t,ht,h'⟩ := C.hits (j+1) m hm ((le_max_left _ _).trans hb) Q (fun u =>
    (Finset.le_sup (f := fun i => complexity (Q i)) (mem_univ u)).trans
      ((le_max_right _ _).trans hb))
  refine ⟨t,ht,hq ⟨(Nat.zero_le _).trans_lt (C.late _ _ ht),fun i => ?_⟩⟩
  refine (h' i).trans (lt_trans ?_ hu)
  unfold err
  rw [pow_succ]
  nlinarith [show (0:ℝ) < (1/2:ℝ)^j by positivity]

end Katznelson.ZeroCase.Window
end

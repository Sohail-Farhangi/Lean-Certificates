module
public import Revision.JDetect
public import Revision.JGauge
public import Revision.JVisits

/-! A nonzero cost on the compact quotient that vanishes on the point stabilizer. -/
@[expose] public section
noncomputable section
namespace Katznelson.Hull
open Finset
open Set Filter Topology Function
open TopologicalSpace

variable {X : Type} [MetricSpace X] [CompactSpace X] {T : System X}
  [hd : Fact (Drive.Distal T)] (L : Subgroup (E T)) [CompactSpace L] (y : X)

def fixes : Subgroup L where
  carrier := {k | k.val.val y = y}
  one_mem' := rfl
  mul_mem' {a b} ha hb := by
    change a.val.val (b.val.val y) = y
    rw [show b.val.val y = y from hb]
    exact ha
  inv_mem' {a} ha := by
    have h : (a.val⁻¹).val (a.val.val y) = y := congrFun (congrArg E.val (inv_mul_cancel a.val)) y
    rw [show a.val.val y = y from ha] at h
    exact h

theorem detects (hne : ∃ k : L, k.val.val y ≠ y) :
    ∃ q : Cost (Torso L), (∀ k : L, k.val.val y = y → q.w (core L k) = 0) ∧
      ∃ k : L, 0 < q.w (core L k) := by
  let H := (fixes L y).map (core L)
  let : CompactSpace (Torso L) := core_compact L
  let : IsTopologicalGroup (Torso L) := core_top L
  have hc : IsClosed (fixes L y : Set L) := isClosed_eq
    ((continuous_apply y).comp ((em T).continuous.comp continuous_subtype_val)) continuous_const
  have ht : IsClosed (H : Set (Torso L)) := (hc.isCompact.image (core_cont L)).isClosed
  obtain ⟨p,hp⟩ : ∃ p : L, core L p ∉ H := by
    by_contra! h
    obtain ⟨k,hk⟩ := hne
    apply hk
    apply full_collapse y _ k
    intro x
    obtain ⟨u,rfl⟩ := proj_surj L x
    obtain ⟨v,hv,he⟩ := Subgroup.mem_map.mp (h u)
    exact ⟨v,hv,(eq_iff_touch _ _).mp he.symm⟩
  obtain ⟨f,hf,he⟩ := right_separator H ht (core L p) hp
  refine ⟨observed f,?_,p,dist_pos.mpr ?_⟩
  · intro k hk
    change dist (scansAll f 1) (scansAll f (core L k)) = 0
    apply dist_eq_zero.mpr
    ext x
    change f (x*1) = f (x*core L k)
    rw [mul_one,he _ _ (Subgroup.mem_map.mpr ⟨k,hk,rfl⟩)]
  intro heq
  have hx := congrArg (fun g : C(Torso L,ℝ) => g 1) heq
  change f (1*1) = f (1*core L p) at hx
  exact hf (by simpa using hx)

end Katznelson.Hull
end

module
public import Revision.XQBend

/-! In a differenced family allocate the original targets at the unshifted labels and the base everywhere else. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial
variable {F P : Finset Pol} {b : Pol} {d : ℕ}

variable {X : Type} [MetricSpace X] {T : System X} {V : Pol → Set X} {W : Set X} {x : X}
def moved (F : Finset Pol) (V : Pol → Set X) (b q : Pol) :=
  if q+b ∈ F then V (q+b) else V 0

omit [MetricSpace X] in
theorem move_home (hb : b ∈ F) : moved F V b 0 = V b := by simp [moved,hb]
omit [MetricSpace X] in
theorem move_start {p : Pol} (hp : p ∈ F) : moved F V b (p-b) = V p := by simp [moved,hp]

omit [MetricSpace X] in
theorem move_previous {m : ℤ} (hm : ∀ p ∈ F, 1 < p.natDegree → ∀ q ∈ F, bend p m ≠ q)
    (hl : ∀ p ∈ F, p.natDegree ≤ 1 → V p = V 0)
    {p : Pol} (hp : p ∈ F) : moved F V b (bend p m-b) = V 0 := by
  rw [moved,sub_add_cancel]
  split
  next h =>
    apply hl _ h
    rw [bend_degree]
    exact le_of_not_gt fun he => hm _ hp he _ h rfl
  rfl

theorem move_ready (hr : Ready T F d V W x) (hb : b ∈ F)
    {E : Finset Pol} (hE : Proper E) {e : ℕ} (he : e = 0 ∨ e ≤ d ∧ b.natDegree ≤ d) :
    ∃ y, Ready T E e (moved F V b) W y := by
  obtain ⟨y,hy,hy'⟩ := hr.common _ hb
  have tr {U : Set X} (h : x ∈ nearSet T U) : y ∈ nearSet T U := whole_near U _ h _ hy'
  refine ⟨y,?_,?_,?_,?_,hr.zone,hr.ambient,hr.ambient x hr.seed _ hy',?_⟩
  · rw [move_home hb]; exact hr.opens _ hb
  · intro p _
    unfold moved
    split
    next h => exact hr.opens _ h
    exact hr.base
  · rwa [move_home hb]
  · intro p _
    unfold moved
    split
    next h => exact tr (hr.common _ h)
    exact tr (near_self hr.init)
  intro p hp hdeg
  have hh := nonconstant hE hp
  obtain ⟨hle,hb'⟩ := he.resolve_left (by omega)
  rw [move_home hb,hr.low _ hb hb',moved]
  split
  next h => exact hr.low _ h ((natDegree_add_le _ _).trans (max_le (hdeg.trans hle) hb'))
  rfl


end Katznelson.Progression
end

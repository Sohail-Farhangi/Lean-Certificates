module
public import Szemeredi.ArrayPacket

/-! # Extending the even-indexed grid by independent auxiliary draws -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter MeasurableSpace
open scoped Classical

namespace Szemeredi.Seeds.Grid

open Graph (Face Cell Hierarchy coordinate field)
open Graph.Hierarchy (Aux Keys uniform)

variable {d : ℕ} {X : Type} [MeasurableSpace X]
  {ρ : ProbabilityMeasure (Cell (Face d) X)} (K : Keys ρ)

def elevate (v : Node d) := reindex (fun _ n => 2*n) v

def onlyA (v : Node d) : Prop := elevate (active v) = v

theorem onlyA_iff (u : Node d) : onlyA u ↔ ∀ i n, u.val i = some n → n%2 = 0 := by
  constructor
  · intro h i n hn
    rw [← (show elevate (active u) = u from h)] at hn
    unfold elevate at hn
    rw [reindex_val] at hn
    cases he : (active u).val i with
    | none => simp [he] at hn
    | some t =>
      simp [he] at hn
      omega
  intro h
  refine Subtype.ext (funext fun i => ?_)
  cases he : u.val i with
  | none => simp [elevate,active,he]
  | some n =>
    have he' := h i n he
    simp [elevate,active,he,he']
    omega

@[simp] theorem active_elevate (u : Node d) : active (elevate u) = u := by
  refine Subtype.ext (funext fun i => ?_)
  cases he : u.val i <;> simp [elevate,active,he]

@[simp] theorem onlyA_elevate (u : Node d) : onlyA (elevate u) := by simp [onlyA]

theorem elevate_inj : Function.Injective (elevate (d := d)) :=
  fun _ _ he => by simpa using congrArg active he

abbrev node_wf (d : ℕ) : WellFounded ((· < ·) : Node d → Node d → Prop) :=
  Subrelation.wf (fun h => support_strict h)
    (InvImage.wf support (Graph.Hierarchy.wfOrder (Face d)))

def child (u : Node d) (i : Iio (support u)) : Node d := cell (address u) i.val

theorem child_lt (u : Node d) (i : Iio (support u)) : child u i < u :=
  (cell_lt (x := address u) (show i.val < support u from i.prop)).trans_eq (cell_address u)

def grow (z : Source d X) : Full d X :=
  (node_wf d).fix (C := fun _ => X) fun u f =>
    if onlyA u then z.1 (active u) else
      K.draw (support u) ((fun i => f (child u i) (child_lt u i)),z.2 u)

theorem grow_apply (z : Source d X) (u : Node d) :
    grow K z u = if onlyA u then z.1 (active u) else
      K.draw (support u) ((fun i => grow K z (child u i)),z.2 u) := by
  unfold grow
  rw [WellFounded.fix_eq]

theorem grow_elevate (z : Source d X) (u : Node d) : grow K z (elevate u) = z.1 u := by
  rw [grow_apply,ite_eq_left (onlyA_elevate u),active_elevate]

theorem grow_meas : Measurable (grow K) := by
  apply Measurable.of_eval
  intro u
  induction u using (node_wf d).induction with
  | h u ih =>
    by_cases h : onlyA u
    · simp only [grow_apply K _ u,ite_eq_left h]
      exact (measurable_pi_apply _).comp measurable_fst
    simp only [grow_apply K _ u,ite_eq_right h]
    exact (K.md _).comp ((Measurable.of_eval fun i => ih _ (child_lt u i)).prodMk
      ((measurable_pi_apply _).comp measurable_snd))

end Szemeredi.Seeds.Grid

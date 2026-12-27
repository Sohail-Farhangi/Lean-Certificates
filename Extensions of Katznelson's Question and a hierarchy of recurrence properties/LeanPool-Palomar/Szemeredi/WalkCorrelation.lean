module

public import Szemeredi.WalkBound
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BoundedContinuousFunction

namespace Szemeredi.Walk

variable {G : Type*} [Group G] [TopologicalSpace G] [DiscreteTopology G]
  {X : Type*} [MeasurableSpace X] {k : ℕ}

def cells (P : PSystem k G X) (A : Fin (k+1) → Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j g) x ∈ A j}

omit [TopologicalSpace G] [DiscreteTopology G] in
theorem cells_meas (P : PSystem k G X) {A : Fin (k+1) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (g : G) : MeasurableSet (cells P A g) := by
  rw [cells, ofPred_forall]
  exact MeasurableSet.iInter fun j => (P.mp _).measurable (hA j)

private def eraseFirst (P : PSystem (k+1) G X) : PSystem k G X where
  μ := P.μ
  prob := P.prob
  T b := P.T (Fin.cons 1 b)
  one x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (1 : Fin k → G) = 1 := by
      funext i; cases i using Fin.cases <;> simp
    rw [e, P.one]
  mul a b x := by
    have e : Fin.cons (α := fun _ : Fin (k+1) => G) 1 (a * b) =
        Fin.cons 1 a * Fin.cons 1 b := by
      funext i; cases i using Fin.cases <;> simp
    rw [e, P.mul]
  mp b := P.mp _

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem prefix_split (j : Fin (k + 1)) (a g : G) :
    prefixMap j.succ (a*g) = prefixMap j.succ a *
      Fin.cons (α := fun _ : Fin (k+1) => G) 1 (prefixMap j g) *
      Fin.cons g (1 : Fin k → G) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [prefixMap]
  | succ i => by_cases e : i.val < j.val <;> simp [prefixMap, e]

private def moving (P : PSystem (k+1) G X) (A : Fin (k+2) → Set X) (g : G) : Set X :=
  {x | ∀ j : Fin (k+1), P.T (prefixMap j.succ g) x ∈ A j.succ}

private def pairCell (P : PSystem (k+1) G X) (A : Fin (k+2) → Set X)
    (a b : G) (j : Fin (k+1)) : Set X :=
  (P.T (prefixMap j.succ a) ⁻¹' A j.succ) ∩ (P.T (prefixMap j.succ b) ⁻¹' A j.succ)

omit [TopologicalSpace G] [DiscreteTopology G] in
private theorem pair_meas (P : PSystem (k+1) G X) {A : Fin (k+2) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (a b : G) (j : Fin (k+1)) :
    MeasurableSet (pairCell P A a b j) :=
  ((P.mp _).measurable (hA _)).inter ((P.mp _).measurable (hA _))

private lemma lower_kernel (P : PSystem (k+1) G X) {A : Fin (k+2) → Set X}
    (hA : ∀ j, MeasurableSet (A j)) (a b : G) :
    event P.μ (fun g => moving P A (a*g) ∩ moving P A (b*g)) =
      event (eraseFirst P).μ (cells (eraseFirst P) (pairCell P A a b)) := by
  ext g
  let t : Fin (k+1) → G := Fin.cons g 1
  have he : moving P A (a*g) ∩ moving P A (b*g) =
      P.T t ⁻¹' cells (eraseFirst P) (pairCell P A a b) g := by
    ext x
    simp only [moving, mem_inter_iff, mem_ofPred_eq, mem_preimage, cells, eraseFirst,
      pairCell, prefix_split, P.mul, forall_and, t]
  rw [event_apply, event_apply, he]
  exact (P.mp t).measureReal_preimage
    (cells_meas _ (pair_meas P hA a b) g).nullMeasurableSet

/-- Random-walk stationarity implies invariance on multiple correlations of indicators. -/
theorem stationary_correlation {F : Finset G} (m : Stationary F) (P : PSystem k G X)
    (A : Fin (k+1) → Set X) (hA : ∀ j, MeasurableSet (A j)) (h : G) (hh : h ∈ F) :
    m.M (left h (event P.μ (cells P A))) = m.M (event P.μ (cells P A)) := by
  induction k generalizing h with
  | zero =>
    apply congrArg m.M
    ext g
    rw [left_apply, event_apply, event_apply]
    have e : cells P A (h*g) = cells P A g := by
      ext x
      simp only [cells, mem_ofPred_eq]
      apply forall_congr'
      intro j
      rw [Subsingleton.elim (prefixMap j (h*g)) (prefixMap j g)]
    rw [e]
  | succ k ih =>
    have he : cells P A = fun g => A 0 ∩ moving P A g := by
      funext g
      ext x
      change (∀ j : Fin (k+2), P.T (prefixMap j g) x ∈ A j) ↔
        x ∈ A 0 ∧ ∀ j : Fin (k+1), P.T (prefixMap j.succ g) x ∈ A j.succ
      have hz : prefixMap (0 : Fin (k+2)) g = 1 := by ext; simp [prefixMap]
      rw [Fin.forall_fin_succ, hz, P.one]
    rw [he]
    refine stationary_event m (hA 0) (moving P A) ?_ ?_ h hh
    · intro g
      rw [moving, ofPred_forall]
      exact MeasurableSet.iInter fun j => (P.mp _).measurable (hA _)
    · intro a b w hw
      rw [lower_kernel P hA a b]
      exact ih (eraseFirst P) (pairCell P A a b) (pair_meas P hA a b) w hw

end Szemeredi.Walk

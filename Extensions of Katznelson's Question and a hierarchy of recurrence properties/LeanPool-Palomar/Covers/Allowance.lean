module
public import Covers.Strip

/-! A backward error bound independent of the length of the modified interval. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stages
open Set Topology Filter Function TopologicalSpace Spin Iris Belief Answer Watch
open scoped Quaternion

scoped instance rawmetric : MetricSpace Raw := metrizableSpaceMetric Raw

variable {S : Set Profile} {P : Choice S} {k : ℕ → Locks}
    {ε : ℝ}

structure Accuracy (P : Choice S) (ε : ℝ) where
  δ : ℕ → ℝ
  pos : ∀ t, 0 < δ t
  result : ∀ {k} (x y : Strip P k), x.Same y → (∀ t, dist (x.c t) (y.c t) < δ t) →
    dist x.view y.view < ε

abbrev Positive := {d : ℝ // 0 < d}

theorem mod_cont {X Y : Type} [MetricSpace X] [CompactSpace X] [MetricSpace Y]
    {f : X → Y} (h : Continuous f) (r : ℝ) (hr : 0 < r) :
    ∃ d > 0, ∀ ⦃x y⦄, dist x y < d → dist (f x) (f y) < r :=
  Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous h) r hr

theorem budget {X K A Y : Type} [MetricSpace X] [CompactSpace X]
    [MetricSpace K] [CompactSpace K] [MetricSpace A] [CompactSpace A] [MetricSpace Y]
    (f : ℕ → (A × K) → X → X) (g : X → Y)
    (hf : ∀ t, Continuous (uncurry (f t))) (hg : Continuous g) (he : 0 < ε) :
    ∃ δ : ℕ → ℝ, (∀ t, 0 < δ t) ∧
    ∀ (k : ℕ → K) (a b : ℕ → A) (x y : ℕ → X),
      (∀ t, x t = f t (a t,k t) (x (t+1))) →
      (∀ t, y t = f t (b t,k t) (y (t+1))) →
      (∀ᶠ t in atTop, y t = x t) → (∀ t, dist (a t) (b t) < δ t) →
      dist (g (x 0)) (g (y 0)) < ε := by
  obtain ⟨d,hd,hr⟩ := mod_cont hg ε he
  choose e ep ew using fun t (r : Positive) => mod_cont (hf t) r.val r.property

  let radii : ℕ → Positive := Nat.rec ⟨d,hd⟩ (fun t v => ⟨e t v,ep t v⟩)
  refine ⟨fun t => (radii (t+1)).val,fun t => (radii (t+1)).property,?_⟩
  intro k a b x y hx hy ht hc
  apply hr
  change dist (x 0) (y 0) < (radii 0).val
  apply Watch.tailwards (P:=fun t => dist (x t) (y t) < (radii t).val)
  · filter_upwards [show ∀ᶠ t in atTop, y t = x t from ht] with t hh
    rw [hh,dist_self]
    exact (radii _).property
  intro t _ ih
  rw [hx t,hy t]
  have hw : dist ((a t,k t),x (t+1)) ((b t,k t),y (t+1)) < e t (radii t) := by
    rw [Prod.dist_eq,Prod.dist_eq,dist_self]
    exact max_lt (max_lt (hc t) (ep t _)) ih
  exact ew t (radii t) hw

theorem allowance (P : Choice S) (he : 0 < ε) : Nonempty (Accuracy P ε) := by
  let _ := metrizableSpaceMetric Locks
  let _ := metrizableSpaceMetric (State S)
  obtain ⟨d,hd,hw⟩ := budget (X:=State S) (K:=Locks) (A:=Raw)
    (fun t => stage t (P t)) see (fun t => stage_cont t (P t)) see_cont he
  exact ⟨⟨d,hd,fun {_} x y => hw _ _ _ x.z y.z x.eqn y.eqn⟩⟩

end Katznelson.Stages
end

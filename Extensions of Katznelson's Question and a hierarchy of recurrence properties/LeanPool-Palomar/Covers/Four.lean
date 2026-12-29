module
public import Covers.Positive
public import Revision.TheoremA

/-! Lemma 14.1: the same open set covers and avoids. -/
@[expose] public section
noncomputable section
namespace Katznelson.ShortCover
open Spin Set Revised

def Short {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    (u : X → Spin) (δ : ℝ) : Prop :=
  ∀ i : Fin 4, ∀ x, dist (u (T^[i.val] x)) (R^i.val * u x) < δ

def Avoid {X : Type} [TopologicalSpace X] (T : X ≃ₜ X)
    (u : X → Spin) (δ : ℝ) (D : Set ℕ) : Prop :=
  ∀ t ∈ D, ∀ x, dist (u (T^[t] x)) (R^5 * u x) < δ

structure Margin where
  c : ℝ
  δ : ℝ
  pos : 0 < c
  dpos : 0 < δ
  near : ∀ {a b : Spin}, dist a b < δ → |f a - f b| < c / 4
  reaches : ∀ q : Spin, ∃ i : Fin 4, c ≤ f (R^i.val*q)

theorem margin : Nonempty Margin := by
  obtain ⟨c,hc,h⟩ := uniform_visit
  obtain ⟨δ,hδ,h'⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f_cont) (c/4) (by positivity)
  exact ⟨⟨c,δ,hc,hδ,fun hh => by rw [← Real.dist_eq]; exact h' hh,h⟩⟩

theorem lemma14_1 {X : Type} [TopologicalSpace X] [Nonempty X] (M : Margin)
    {T : X ≃ₜ X} {u : X → Spin} {D : Set ℕ} (hu : Continuous u)
    (hc : Short T u M.δ) (ha : Avoid T u M.δ D) :
    FourOpen T D {x | M.c/2 < f (u x)} := by
  have visit (x : X) : ∃ i : Fin 4, M.c/2 < f (u (T^[i.val] x)) := by
    obtain ⟨i,hi⟩ := M.reaches (u x)
    exact ⟨i,by linarith [(abs_lt.mp (M.near (hc i x))).1,M.pos]⟩
  obtain ⟨i,hi⟩ := visit (Classical.arbitrary X)
  refine ⟨isOpen_lt continuous_const (f_cont.comp hu),⟨_,hi⟩,?_,?_⟩
  · refine Set.eq_univ_iff_forall.mpr fun x => ?_
    obtain ⟨j,hj⟩ := visit x
    exact mem_iUnion.mpr ⟨j,hj⟩
  intro t ht
  apply Set.eq_empty_of_forall_notMem
  rintro x ⟨hx,hx'⟩
  change M.c/2 < f (u x) at hx
  change M.c/2 < f (u (T^[t] x)) at hx'
  have e := (abs_lt.mp (M.near (ha t ht x))).2
  rw [f_five] at e
  linarith [M.pos]

end Katznelson.ShortCover
end

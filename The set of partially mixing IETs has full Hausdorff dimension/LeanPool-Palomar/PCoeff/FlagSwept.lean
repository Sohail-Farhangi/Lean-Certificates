module

public import PCoeff.FlagSweep
public import PCoeff.MakeCut

/-! # Positive loops with a sweep in the two directions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}


theorem sweep_all (hp : Suspend.Standard p) :
    ∃ l, Walk p l p ∧ Sweep p l := by
  obtain ⟨hp,a,b,U,V,_,ht,hb⟩ := hp
  have h₁ : p = orient .top ((a::U)++[b]) (b::(V++[a])) := by
    cases p
    exact congrArg₂ Rows.mk ht hb
  have h₂ : p = orient .bottom ((b::V)++[a]) (a::(U++[b])) := by
    cases p
    exact congrArg₂ Rows.mk ht hb
  obtain ⟨l,hl,hl'⟩ := sweep_one hp h₁
  obtain ⟨v,hv,hv'⟩ := sweep_one hp h₂
  refine ⟨l++v,hl.append hv,fun s i h ↦ ?_⟩
  cases s
  · obtain ⟨e,he,hh⟩ := hl' i h
    exact ⟨e,List.mem_append_left _ he,hh⟩
  obtain ⟨e,he,hh⟩ := hv' i h
  exact ⟨e,List.mem_append_right _ he,hh⟩

def Swept (p : Rows (Fin k)) (l : List (Arrow (Fin k))) :=
  ∃ u v, l = u++v ∧ Walk p u p ∧ Walk p v p ∧
    (∀ i j, 0 < product ℝ u i j) ∧ Sweep p v

end Order

end PMix.Fixed

module

public import PCoeff.SuffixRotate
public import PCoeff.FlagEmbed

/-! # All labels can be exposed by the two full rotations -/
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

variable {s : Side}


open Suspend

theorem standard_arena (h : Standard p) : ∃ N, Arena p N := by
  obtain ⟨hp,a,b,U,V,ha,ht,hb⟩ := h
  have he : p = orient .top ((a::U)++[b]) (b::(V++[a])) := by
    cases p
    simp only [orient,Rows.mk.injEq]
    exact ⟨ht,hb⟩
  have he' : Ends p b a := ⟨.top,a::U,b::V,he⟩
  refine arena_of_access hp ⟨b,a,ha.symm,he'⟩ fun i ↦ ?_
  by_cases hh : i = b
  · subst i
    exact ⟨p,a,reach_self _,he'⟩
  have hi : i ∈ V++[a] := by simpa [hb,hh] using (hp.2.2 i).2
  obtain ⟨q,L,hq,hq'⟩ := rotate (A:=a::U) (B:=[]) (a:=b) (s:=.top) hp he hi
  exact ⟨q,b,hq,Ends.swap ⟨.top,a::U,b::L,hq'⟩⟩

end Order

end PMix.Fixed

module

public import PCoeff.SuffixRotate
public import PCoeff.FlagEmbed

/-! # A single hub for the playing pairs -/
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

def Star (p : Rows (Fin k)) (b : Fin k) := ∀ i, i ≠ b → ∃ q, Reach p q ∧ Ends q i b

theorem star_exists (h : Standard p) : ∃ b, Star p b := by
  obtain ⟨hp,a,b,U,V,ha,ht,hb⟩ := h
  have he : p = orient .top ((a::U)++[b]) (b::(V++[a])) := by
    cases p
    simp only [orient,Rows.mk.injEq]
    exact ⟨ht,hb⟩
  refine ⟨b,fun i hh ↦ ?_⟩
  have hi : i ∈ V++[a] := by simpa [hb,hh] using (hp.2.2 i).2
  obtain ⟨q,L,hq,hq'⟩ := rotate (A:=a::U) (B:=[]) (a:=b) (s:=.top) hp he hi
  exact ⟨q,hq,Ends.swap ⟨.top,a::U,b::L,hq'⟩⟩

end Order

end PMix.Fixed

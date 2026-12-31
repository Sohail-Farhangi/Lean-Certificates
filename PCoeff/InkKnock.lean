module

public import PCoeff.InkContact

/-! # The last two active labels cannot confront one another -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Ink
variable {F' : ℝ → ℝ} {n : ℕ} {y : Fin k → ℝ} {C D E : List (Fin k)}


theorem knock (σ : Side) (hi : i ≠ j) (hw : w ≠ j) (hiw : i ≠ w)
    (hs : Solitary p) (hp : p.Valid) (h : p = orient σ (A ++ [i]) V)
    (hl : LastEdge V (delta [i,j] w) j) (he : height p (delta [i,j] w) = 0) : False := by
  have hn : V.Nodup ∧ i ∈ V := by
    subst p
    cases σ with
    | top => exact ⟨hp.2.1,(hp.2.2 i).2⟩
    | bottom => exact ⟨hp.1,(hp.2.2 i).1⟩
  obtain ⟨B,C,rfl,hC⟩ := hl
  have hb : i ∈ B := by
    rcases List.mem_append.mp hn.2 with h|h
    · exact h
    have hj := hC _ ((List.mem_cons.mp h).resolve_left hi)
    simp [triple,hi,hiw] at hj
  obtain ⟨D,E,rfl,hD⟩ := List.eq_append_cons_of_mem hb
  have hh := hn.1
  rw [List.append_assoc,List.cons_append] at hh h
  have hf := (List.nodup_cons.mp (List.nodup_append.mp hh).2.1).1
  rw [List.mem_append,not_or] at hf
  have hl := walk_run σ i A D E (j::C).reverse hD hf.1 (by rw [List.mem_reverse]; exact hf.2)
  rw [List.reverse_reverse,← h] at hl
  have hg : height (orient σ (A++[i]) (D ++ i::((j::C)++E))) (Pi.single j 1 - Pi.single w 1) = 0 := by
    rw [height_walk hl hp]
    have hk : arrows σ i (j::C).reverse = arrows σ i C.reverse ++ [⟨σ,i,j⟩] := by
      simp [arrows]
    rw [hk,product_append,← mulVec_mulVec,show product ℝ [⟨σ,i,j⟩] =
      Arrow.matrix ℝ ⟨σ,i,j⟩ by simp [product],touch i hw,zero_run σ i
      (fun o ho ↦ hC _ (List.mem_reverse.mp ho)),he,zero_vecMul]
  apply hw
  symm
  apply hs _ ⟨_,hl⟩
  intro u
  simpa only [dotProduct_single_one] using roof_eq (hl.valid hp) hg u

end Ink

end Hinge

end Prism
end PMix.Fixed

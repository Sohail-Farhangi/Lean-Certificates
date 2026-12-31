module

public import PCoeff.ColumnLength

/-! # Long first returns cannot coexist with an early visible marker -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Speed
open PMix.Rauzy Matrix Finset
open scoped Matrix
variable {k N : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {W l : List (Arrow (Fin k))} {x y : Fin k → ℝ} {M D K B m : ℝ}

variable {A J v w : List (Arrow (Fin k))} {ρ : ℝ}


theorem marked_comparison (hA : Walk r A r) (hJ : Walk r J r)
    (hi : FirstGap r A J v) (hw : Walk r w r)
    {z : Fin k → ℝ} (hx : z ∈ raw (marked A J v)) (hy : z ∈ raw (marked A J w)) :
    (marked A J v).length ≤ (marked A J w).length := by
  by_contra! h
  obtain ⟨t,ht,_⟩ := (marked_walk hA hJ hw).raw_rest
    (marked_walk hA hJ hi.1) hy hx h.le
  have he := hi.2 w hw t ht
  rw [marked_len,marked_len] at h
  omega

theorem fast_segment (hA : Walk r A r) (hJ : Walk r J r)
    (hi : FirstGap r A J v) {z : Fin k → ℝ}
    (hx : z ∈ raw (marked A J v)) (hy : z ∈ visible r (J++A++J) B r 1) :
    length (Rauzy.segment A J v) ≤ k*B := by
  obtain ⟨l,hl,hy,hB⟩ := hy
  rw [← List.append_assoc,← List.append_assoc] at hy hB
  have hz := hA.raw_prefix (hJ.raw_prefix hy)
  have hu : z ∈ raw J := by
    rw [marked,Rauzy.segment] at hx
    exact hi.1.raw_prefix (hA.raw_prefix (hJ.raw_prefix hx))
  obtain ⟨w,hw,hg⟩ := hJ.raw_rest (hl.append hJ) hu hz
    (by rw [List.length_append]; omega)
  rw [hw] at hy hB
  change z ∈ raw (marked A J w) at hy
  change ∀ i, final (marked A J w) 1 i ≤ B at hB
  have hm := marked_comparison hA hJ hi hg hx hy
  obtain ⟨t,ht,_⟩ := (marked_walk hA hJ hi.1).raw_rest
    (marked_walk hA hJ hg) hx hy hm
  rw [ht] at hB
  have hc : ∀ i, final (Rauzy.segment A J v) 1 i ≤ B := fun i ↦
    (final_prefix _ J i).trans ((final_prefix (marked A J v) t i).trans (hB i))
  simpa only [length,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ hc i)

end Speed

end PMix.Fixed

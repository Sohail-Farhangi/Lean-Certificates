module

public import PMix.Tours
public import PMix.ReturnSection
public import PMix.FactorMarker

/-! # A positive section with no overlapping markers -/
@[expose] public section
noncomputable section
open Matrix
namespace PMix.Reversal
open PMix.Rauzy PMix.Marker

variable {n : ℕ}

theorem tail_sides (hn : 0 < n) :
    ∃ v, (topWord n ++ positiveWord n ++ positiveWord n).map Arrow.side =
      Side.top :: v ++ [.top] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : List.replicate (d+1) Side.top = List.replicate d .top ++ [.top] := by
    rw [List.replicate_add]; rfl
  generalize he : positiveWord (d+1) = w
  obtain ⟨u,hu⟩ : ∃ u, w.map Arrow.side = u ++ [.top] := by
    rw [← he, positiveWord, List.map_append,topWord_sides,h,← List.append_assoc]
    exact ⟨_,rfl⟩
  rw [List.map_append,List.map_append,topWord_sides,List.replicate_succ,hu,
    ← List.append_assoc]
  exact ⟨_,rfl⟩

structure Marking (n : ℕ) where
  A : List (Arrow (Fin (n+1)))
  B : List (Arrow (Fin (n+1)))
  left : Walk (reversal n) A (reversal n)
  right : Walk (reversal n) B (reversal n)
  posA : ∀ i j, 0 < product ℝ A i j
  posB : ∀ i j, 0 < product ℝ B i j
  len : 0 < (A ++ B).length
  clean : Clean (A ++ B)

theorem marking_exists (hn : 0 < n) : Nonempty (Marking n) := by
  obtain ⟨v,hv⟩ := tail_sides hn
  let m := v.length + 2
  let l := copies (bottomWord n) m
  have hw := ((walk_bottom hn).copies m).append (walk_topLoop n)
  have he : (l ++ topWord n ++ positiveWord n ++ positiveWord n).map Arrow.side =
      List.replicate (m*n) .bottom ++ .top :: v ++ [.top] := by
    rw [List.append_assoc l,List.append_assoc l,List.map_append,hv,← List.append_assoc]
    rw [show l.map Arrow.side = _ from copies_side (bottom_sides n) m]
  refine ⟨⟨l ++ topWord n ++ positiveWord n,positiveWord n,hw.append (walk_positiveLoop n),
    walk_positiveLoop n,?_,positiveWord_pos n,?_,?_⟩⟩
  · intro i j
    rw [product_append]
    exact hw.product_pos (y := fun x ↦ product ℝ (positiveWord n) x j)
      (fun x ↦ positiveWord_pos n x j) i
  · rw [← List.length_map (f := Arrow.side),he]
    simp
  · apply Clean.of_map Arrow.side
    rw [he]
    exact clean_replicate (by decide) v (Nat.le_mul_of_pos_right m hn)

def Marking.sectionMap (M : Marking (n+1)) : Section n :=
  markedSection M.left M.right M.posA M.posB

end PMix.Reversal

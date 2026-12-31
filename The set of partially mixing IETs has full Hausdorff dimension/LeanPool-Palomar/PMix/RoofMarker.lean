module

public import PMix.RoofRatio
public import PMix.SectorRoom

/-! # Unbordered markers with a prescribed left suffix -/
@[expose] public section
noncomputable section
namespace PMix.Reversal
open Matrix Finset PMix.Rauzy
open scoped Matrix

namespace Roof
variable {n : ℕ}


open Marker

theorem tail (hn : 0 < n) (u : List (Arrow (Fin (n+1)))) :
    ∃ v, (topWord n ++ positiveWord n ++ u ++ positiveWord n).map Arrow.side =
      Side.top :: v ++ [.top] := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have h : List.replicate (d+1) Side.top = List.replicate d .top ++ [.top] := by
    rw [List.replicate_add]; rfl
  generalize he : positiveWord (d+1) = w
  obtain ⟨v,hv⟩ : ∃ v, w.map Arrow.side = v ++ [.top] := by
    rw [← he,positiveWord,List.map_append,topWord_sides,h,← List.append_assoc]
    exact ⟨_,rfl⟩
  rw [List.map_append,List.map_append,List.map_append,topWord_sides,List.replicate_succ,hv,
      ← List.append_assoc]
  exact ⟨_,rfl⟩

theorem with_suffix (hn : 0 < n) {u : List (Arrow (Fin (n+1)))}
    (hu : Walk (reversal n) u (reversal n)) :
    ∃ (M : Marking n) (w : List (Arrow (Fin (n+1)))),
      Walk (reversal n) w (reversal n) ∧ M.A = w ++ positiveWord n ++ u ∧
        M.B = positiveWord n := by
  obtain ⟨v,hv⟩ := tail hn u
  let m := v.length + 2
  let l := copies (bottomWord n) m
  have hw := ((walk_bottom hn).copies m).append (walk_topLoop n)
  have he : (l ++ topWord n ++ positiveWord n ++ u ++ positiveWord n).map Arrow.side =
      List.replicate (m*n) .bottom ++ .top :: v ++ [.top] := by
    rw [List.append_assoc l,List.append_assoc l,List.append_assoc l,List.map_append,hv,
        ← List.append_assoc]
    rw [show l.map Arrow.side = _ from copies_side (bottom_sides n) m]
  refine ⟨⟨l ++ topWord n ++ positiveWord n ++ u,positiveWord n,
    (hw.append (walk_positiveLoop n)).append hu,walk_positiveLoop n,?_,positiveWord_pos n,?_,?_⟩,
    l ++ topWord n,hw,rfl,rfl⟩
  · intro i j
    rw [product_append]
    apply pull hu.positiveColumns (r := fun a ↦ product ℝ (l ++ topWord n ++ positiveWord n) i a)
    intro a
    rw [product_append]
    exact hw.product_pos (y := fun x ↦ product ℝ (positiveWord n) x a)
      (fun x ↦ positiveWord_pos n x a) i
  · rw [← List.length_map (f := Arrow.side),he]
    simp
  · apply Clean.of_map Arrow.side
    rw [he]
    exact clean_replicate (by decide) v (Nat.le_mul_of_pos_right m hn)

end Roof
end PMix.Reversal

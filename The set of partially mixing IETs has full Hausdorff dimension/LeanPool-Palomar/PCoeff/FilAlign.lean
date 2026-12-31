module

public import PCoeff.FilNext

/-! # After two specified adjacent steps the terminal triple is forced -/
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

namespace Strand
open Mosaic Thread
variable {X y v : Fin k → ℝ} {C : List (Fin k)} {u : ℝ}

variable {e : Arrow (Fin k)} {M N : List (Arrow (Fin k))}

open Rank
variable {Y : Fin k → ℝ} {σ : Side}

variable {m n : Fin k}

variable {R : ℝ}


theorem near_end (L : Loop p i w) (hi : After p.top i j) (hj : After p.top j w) :
    Fan p i j w := by
  refine ⟨L,?_⟩
  have hn := L.valid.1
  obtain ⟨U,hu⟩ := L.top
  have hm := (L.valid.2.2 i).1
  rw [hu] at hm
  obtain ⟨A,B,rfl,hb⟩ := List.eq_append_cons_of_mem
    ((List.mem_append.mp hm).resolve_right (by simp [L.ne]))
  rw [hu,List.append_assoc,List.cons_append] at hn
  rw [List.append_assoc,List.cons_append] at hu
  have hh : position p.top 1 w = position p.top 1 i + 1 + 1 := by rw [hj,hi]; rfl
  have he : position p.top 1 w = spanLen A 1 + (1 + spanLen B 1) := by
    rw [hu,← List.cons_append,← List.append_assoc]
    have hn' : (A ++ i :: B ++ [w]).Nodup := by
      rwa [List.append_assoc,List.cons_append]
    rw [suffix_position hn',spanLen_append]
    simp [spanLen]
  rw [he,hu,suffix_position hn] at hh
  have h₁ : spanLen B (1 : Fin k → ℝ) = 1 := by linarith
  have h₂ : B.length = 1 := by
    have hh : spanLen B (1:Fin k → ℝ) = B.length := by
      clear h₁ he hh hm hu hn
      induction B with
      | nil => simp [spanLen]
      | cons a b ih =>
        simp [spanLen] at ih ⊢
        linarith
    rw [hh] at h₁
    exact_mod_cast h₁
  obtain ⟨m,rfl⟩ := List.length_eq_one_iff.mp h₂
  have ht : p.top = A++[i,m,w] := hu
  have ha : position p.top 1 j = position p.top 1 m := by
    have hn₁ : (A ++ [i,m,w]).Nodup := hn
    rw [hi,ht,suffix_position hn₁]
    have hn' : (A++[i]++[m,w]).Nodup := by simpa using hn
    rw [show A++[i,m,w] = A++[i]++[m,w] by simp,suffix_position hn',spanLen_append]
    simp [spanLen]
  have hw : j = m := by
    refine piece_unique (x:=(1:Fin k → ℝ)) (fun _ ↦ zero_lt_one)
      (t:=position p.top 1 j) ?_ ?_ (L.valid.2.2 j).1 (L.valid.2.2 m).1
    · simp [piece]
    rw [ha]; simp [piece]
  subst m
  exact ⟨_,ht⟩

end Strand

end Hinge

end Prism
end PMix.Fixed

module

public import PCoeff.NoSplit
public import PMix.Ends

/-! # A common initial alphabet gives an invariant initial interval -/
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


def split (p : Rows (Fin k)) :=
  ∃ A B V W : List (Fin k), p.top = A++V ∧ p.bottom = B++W ∧
    A ≠ [] ∧ V ≠ [] ∧ W ≠ [] ∧ A.Perm B

theorem span_pos (hx : ∀ i, 0 < x i) (hA : A ≠ []) : 0 < spanLen A x := by
  cases A with
  | nil => contradiction
  | cons i A =>
    simpa only [spanLen,List.map_cons,List.sum_cons] using
      add_pos_of_pos_of_nonneg (hx i) (spanLen_nonneg A hx)

theorem pos_end (hx : ∀ i, 0 < x i) (hi : i ∈ A) :
    position A x i + x i ≤ spanLen A x := by
  obtain ⟨b,c,rfl,hb⟩ := List.eq_append_cons_of_mem hi
  rw [position_at _ _ hb,spanLen_append,show spanLen (i::c) x = x i+spanLen c x by simp [spanLen]]
  linarith only [spanLen_nonneg c hx]

theorem irreducible (hp : p.Valid) (hx : Normalized x) (h : hasPM (p.iet x)) :
    ¬split p := by
  rintro ⟨A,B,V,W,ht,hb,hA,hV,_,he⟩
  have hu := spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1) x
  have hn := hp.1
  rw [ht] at hn
  rw [ht,spanLen_append,hx.2] at hu
  refine no_split h (span_pos hx.1 hA) (by linarith only [hu,span_pos hx.1 hV]) ?_
  intro t h'
  obtain ⟨i,hi,hi'⟩ := piece_exists (List.nodup_append'.mp hn).1 h'
  have hg : t ∈ piece p.top x i := by rwa [ht,piece,position_in _ _ hi]
  have hh : i ∈ B := he.mem_iff.mp hi
  rw [hp.iet_apply hx.1 hg,ht,hb,position_in _ _ hi,position_in _ _ hh]
  have heq : spanLen A x = spanLen B x := (he.map x).sum_eq
  rw [piece,mem_Ico] at hi'
  rw [mem_Ico,heq]
  constructor
  · linarith only [hi'.1,position_nonneg B i hx.1]
  linarith only [hi'.2,pos_end hx.1 hh]

end Order

end PMix.Fixed

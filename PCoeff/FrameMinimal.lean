module

public import PCoeff.Valley

/-! # A minimum has matching initial subalphabets -/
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


theorem Frame.improve (h : Frame p s a b A B V W) (hp : p.Valid) (hr : Reach r p)
    (hi : i ∈ A) (hj : i ∈ W++[b]) :
    ∃ n, witness r n ∧ n < A.length+B.length := by
  have ht : p = orient s ((A++b::V)++[a]) (B++a::(W++[b])) := by
    simpa only [Frame,List.append_assoc,List.cons_append] using h
  obtain ⟨q,L,hq,he⟩ := rotate hp ht hj
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hi
  refine ⟨_,⟨q,s,a,i,u,B,v++b::V,L,reach_more hr hq,?_,rfl⟩,?_⟩
  · unfold Frame
    simpa only [List.append_assoc,List.cons_append] using he
  simp only [List.length_append,List.length_cons]
  omega

theorem Frame.sub (h : Frame p s a b A B V W) (hp : p.Valid) (hr : Reach r p)
    (hmin : ∀ n, witness r n → A.length + B.length ≤ n) (hi : i ∈ A) :
    i ∈ B := by
  have ht := (hp.winning s).1
  have hb := (hp.losing s).2 i
  unfold Frame at h
  rw [h,winning_orient] at ht
  rw [h,losing_orient] at hb
  refine (List.mem_append.mp hb).resolve_right fun hj ↦ ?_
  rcases List.mem_cons.mp hj with he|he
  · subst i
    exact ht.disjoint hi (by simp)
  obtain ⟨n,hn,hl⟩ := Frame.improve h hp hr hi he
  exact hl.not_ge (hmin n hn)

theorem Frame.perm (h : Frame p s a b A B V W) (hp : p.Valid) (hr : Reach r p)
    (hmin : ∀ n, witness r n → A.length + B.length ≤ n) : A.Perm B := by
  have ht := (hp.winning s).1
  have hb := (hp.losing s).1
  have he := h
  unfold Frame at he
  rw [he,winning_orient] at ht
  rw [he,losing_orient] at hb
  refine (List.perm_ext_iff_of_nodup (List.nodup_append'.mp ht).1
    (List.nodup_append'.mp hb).1).mpr fun i ↦ ?_
  exact ⟨h.sub hp hr hmin,h.swap.sub hp hr (by rwa [Nat.add_comm])⟩

theorem no_split_reach (hp : p.Valid) (hs : ¬split p) (h : Reach p r) : ¬split r := by
  obtain ⟨l,hl⟩ := h.choose_spec.reverse
  exact fun hh ↦ hs (walk_split hl (h.valid hp) hh)

end Order

end PMix.Fixed

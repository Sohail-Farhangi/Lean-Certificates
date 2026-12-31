module

public import PCoeff.FrameMinimal
public import PCoeff.FlagEmbed

/-! # The standard representative lemma, using only labelled moves -/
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

theorem Frame.standard (h : Frame p s a b [] [] V W) (hp : p.Valid) : Standard p := by
  have ht := (hp.winning s).1
  have he : p = orient s (b::(V++[a])) (a::(W++[b])) := h
  rw [he,winning_orient] at ht
  have hn : b ≠ a := fun hh ↦ (List.nodup_cons.mp ht).1 (by simp [hh])
  refine ⟨hp,?_⟩
  cases s
  · exact ⟨b,a,V,W,hn,by rw [he]; rfl, by rw [he]; rfl⟩
  exact ⟨a,b,W,V,hn.symm,by rw [he]; rfl,by rw [he]; rfl⟩

theorem standard_reach (hk : 2 ≤ k) (hr : r.Valid) (hs : ¬split r) :
    ∃ p, Reach r p ∧ Standard p := by
  classical
  have hn := witness_exists hk hr hs
  obtain ⟨p,s,a,b,A,B,V,W,hrp,hf,he⟩ := Nat.find_spec hn
  have hp := hrp.valid hr
  have h : A.Perm B := hf.perm hp hrp (by rw [he]; exact fun _ ↦ Nat.find_min' hn)
  have hu : A = [] := by
    by_contra hu
    apply no_split_reach hr hs hrp
    unfold Frame at hf
    rw [hf,orient_split]
    exact ⟨A,B,_,_,rfl,rfl,hu,by simp,by simp,h⟩
  have hv : B = [] := List.length_eq_zero_iff.mp (h.length_eq.symm.trans (by rw [hu]; rfl))
  subst A B
  exact ⟨p,hrp,hf.standard hp⟩

end Order

end PMix.Fixed

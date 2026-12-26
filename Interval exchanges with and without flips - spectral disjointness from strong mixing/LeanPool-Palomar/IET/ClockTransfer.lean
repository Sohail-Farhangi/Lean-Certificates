module

public import IET.ClockSlide

/-!
# Composition of the endpoint action

One transformation on endpoint data simultaneously implements the
forward prefix matrix on cochains and the inverse transpose of the
opposite-character matrix on cycles. On zero cochains the redundant
vertex coordinates transform by monomial rows, also after composition.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F] [DecidableEq ι] [Fintype ι]

def Valid (u v : List ι) (q : ι → Fˣ) (d : Data ι F) : Prop :=
  Fits q d ∧ ∃ c e, Paths u v d c e

structure Transfer (φ : Laurent Δ →+* F) (g : ι → Δ) (w : ι → List ι)
    (u v u' v' : List ι) where
  T : Data ι F → Data ι F
  valid : ∀ d, Valid u v (labels φ g) d → Valid u' v' (labels φ (next g w)) (T d)
  forward : ∀ d, Valid u v (labels φ g) d →
    cochain (labels φ (next g w)) (T d) = B φ g w *ᵥ cochain (labels φ g) d
  dual : ∀ d, Valid u v (labels φ g) d → ∀ x,
    (∑ i, (B φ (-g) w *ᵥ x) i * cycle (T d) i) = ∑ i, x i * cycle d i
  rows : Rows (weight φ).range (Homogeneous u v (labels φ g)) T

variable {φ : Laurent Δ →+* F} {g : ι → Δ} {u v u' v' u'' v'' : List ι}
  {w w' : ι → List ι}

omit [DecidableEq ι] [Fintype ι] in
theorem valid_of_homogeneous {q : ι → Fˣ} {d : Data ι F} (h : Homogeneous u v q d) :
    Valid u v q d := ⟨h.1,h.2.1⟩

theorem Transfer.homogeneous (P : Transfer φ g w u v u' v') (d : Data ι F)
    (hd : Homogeneous u v (labels φ g) d) :
    Homogeneous u' v' (labels φ (next g w)) (P.T d) := by
  have h := valid_of_homogeneous hd
  exact ⟨(P.valid d h).1,(P.valid d h).2,
    by rw [P.forward d h, hd.2.2,Matrix.mulVec_zero]⟩

def Transfer.comp (P : Transfer φ g w u v u' v')
    (Q : Transfer φ (next g w) w' u' v' u'' v'') :
    Transfer φ g (fun i => (w' i).flatMap w) u v u'' v'' where
  T := Q.T ∘ P.T
  valid d hd := by
    rw [next_comp]
    exact Q.valid _ (P.valid d hd)
  forward d hd := by
    rw [next_comp,Function.comp_apply,Q.forward _ (P.valid d hd),P.forward d hd,
      Matrix.mulVec_mulVec,B_comp]
  dual d hd x := by
    rw [B_comp,next_neg,← Matrix.mulVec_mulVec]
    exact (Q.dual _ (P.valid d hd) _).trans (P.dual d hd x)
  rows := Q.rows.comp P.rows P.homogeneous

/-- A common interface for all four elementary moves. -/
def Transfer.elementary (φ : Laurent Δ →+* F) (g : ι → Δ) (a b j : ι)
    (T : Data ι F → Data ι F)
    (ht : ∀ d, Valid u v (labels φ g) d →
      Valid u' v' (gain (labels φ g) a b j) (T d) ∧
      cochain (gain (labels φ g) a b j) (T d) =
        prefixAct (labels φ g) a b j (cochain (labels φ g) d))
    (hp : ∀ d, Valid u v (labels φ g) d → ∀ x,
      (∑ i, prefixAct (invGain (labels φ g)) a b j x i * cycle (T d) i) =
      ∑ i, x i * cycle d i)
    (hr : Rows (weight φ).range (Homogeneous u v (labels φ g)) T) :
    Transfer φ g (word a b j) u v u' v' where
  T := T
  valid d hd := by rw [labels_step]; exact (ht d hd).1
  forward d hd := by rw [labels_step,step_action]; exact (ht d hd).2
  dual d hd x := by rw [step_action,labels_neg]; exact hp d hd x
  rows := hr

omit [Fintype ι] [DecidableEq ι] in
theorem rows_mono {P Q : Data ι F → Prop} {T : Data ι F → Data ι F} {M : Subgroup Fˣ}
    (hr : Rows M Q T) (h : ∀ d, P d → Q d) : Rows M P T := by
  intro i
  obtain ⟨j,c,hc,he⟩ := hr i
  exact ⟨j,c,hc,fun d hd => he d (h d hd)⟩

variable (φ : Laurent Δ →+* F) (g : ι → Δ)
  {a b : ι} {t s l : List ι}

omit [Fintype ι] [DecidableEq ι] in
theorem label_mem (b : ι) : labels φ g b ∈ (weight φ).range := ⟨_,rfl⟩

def topRight (ht : (t ++ [a]).Nodup) (hs : (s ++ a :: (l ++ [b])).Nodup) :
    Transfer φ g (word a b b) (t ++ [a]) (s ++ a :: (l ++ [b]))
      (t ++ [a]) (s ++ a :: b :: l) := by
  refine Transfer.elementary φ g a b b (fun d => topMove (labels φ g) d a b) ?_ ?_ ?_
  · rintro d ⟨hd,c,e,hu,hv⟩
    obtain ⟨h₁,h₂,hf,hc⟩ := top_step hd hu hv ht hs
    exact ⟨⟨hf,_,_,h₁,h₂⟩,hc⟩
  · rintro d ⟨hd,c,e,hu,hv⟩ x
    exact top_pair (slide_ne hs) (top_paths (labels φ g) hu hv ht hs).2.2 hd x
  · exact rows_mono (top_rows a b (label_mem φ g b)) fun _ hd => hd.2.2

def bottomRight (ht : (t ++ b :: (l ++ [a])).Nodup) (hs : (s ++ [b]).Nodup) :
    Transfer φ g (word a b a) (t ++ b :: (l ++ [a])) (s ++ [b])
      (t ++ b :: a :: l) (s ++ [b]) := by
  refine Transfer.elementary φ g a b a (fun d => bottomMove (labels φ g) d a b) ?_ ?_ ?_
  · rintro d ⟨hd,c,e,hu,hv⟩
    obtain ⟨h₁,h₂,hf,hc⟩ := bottom_step hd hu hv ht hs
    exact ⟨⟨hf,_,_,h₁,h₂⟩,hc⟩
  · exact fun d _ x => bottom_pair (slide_ne ht).symm d _ x
  · apply rows_mono (bottom_rows a b (label_mem φ g b))
    rintro d ⟨hd,⟨c,e,hu,hv⟩,hz⟩
    exact ⟨hd,hz,(bottom_paths (labels φ g) hu hv ht hs).2.2⟩

def topLeft (ht : (a :: t).Nodup) (hs : (b :: (l ++ a :: s)).Nodup) :
    Transfer φ g (word a b b) (a :: t) (b :: (l ++ a :: s))
      (a :: t) (l ++ b :: a :: s) := by
  refine Transfer.elementary φ g a b b (fun d => topLeftMove (labels φ g) d a b) ?_ ?_ ?_
  · rintro d ⟨hd,c,e,hu,hv⟩
    obtain ⟨h₁,h₂,hf,hc⟩ := top_left_step hd hu hv ht hs
    exact ⟨⟨hf,_,_,h₁,h₂⟩,hc⟩
  · rintro d ⟨hd,c,e,hu,hv⟩ x
    have hab : a ≠ b := fun h => (List.nodup_cons.mp hs).1 (by simp [← h])
    exact top_left_pair hab (top_left_paths (labels φ g) hu hv ht hs).2.2 hd x
  · exact rows_mono (top_left_rows a b (label_mem φ g b)) fun _ hd => ⟨hd.1,hd.2.2⟩

def bottomLeft (ht : (a :: (l ++ b :: t)).Nodup) (hs : (b :: s).Nodup) :
    Transfer φ g (word a b a) (a :: (l ++ b :: t)) (b :: s)
      (l ++ a :: b :: t) (b :: s) := by
  refine Transfer.elementary φ g a b a (fun d => bottomLeftMove (labels φ g) d a b) ?_ ?_ ?_
  · rintro d ⟨hd,c,e,hu,hv⟩
    obtain ⟨h₁,h₂,hf,hc⟩ := bottom_left_step hd hu hv ht hs
    exact ⟨⟨hf,_,_,h₁,h₂⟩,hc⟩
  · have hab : a ≠ b := fun h => (List.nodup_cons.mp ht).1 (by simp [h])
    exact fun d _ x => bottom_left_pair hab d _ x
  · apply rows_mono (bottom_left_rows a b (label_mem φ g b))
    rintro d ⟨hd,⟨c,e,hu,hv⟩,hz⟩
    exact ⟨hd,hz,(bottom_left_paths (labels φ g) hu hv ht hs).2.2⟩

end IET.Slide

end

module

public import IET.ClockTransfer

/-!
# A word path from elementary slides and relabelings

The path records chronological words. Its two simultaneous outputs
are unimodularity of the clock map and invertibility of the prefix
matrix already over the Laurent ring, together with endpoint transport.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Endpoint IET.Vertex IET.Clock
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F]

def rename (σ : ι ≃ ι) (d : Data ι F) : Data ι F :=
  ⟨d.L ∘ σ,d.R ∘ σ,d.l ∘ σ,d.r ∘ σ⟩

omit [Field F] in
theorem rename_path (σ : ι ≃ ι) (A B : ι → F) (u : List ι) (x y : F)
    (h : Endpoint.Path A B x u y) :
    Endpoint.Path (A ∘ σ) (B ∘ σ) x (u.map σ.symm) y := by
  induction u generalizing x with
  | nil => exact h
  | cons i t ih =>
    simp only [Endpoint.Path,List.map_cons,Function.comp_apply,Equiv.apply_symm_apply] at h ⊢
    exact ⟨h.1,ih _ h.2⟩

variable [DecidableEq ι] [Fintype ι]

theorem rename_action (φ : Laurent Δ →+* F) (g : ι → Δ) (σ : ι ≃ ι) (x : ι → F) :
    B φ g (fun i => [σ i]) *ᵥ x = x ∘ σ := by
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp [B,Prefix.polynomial,Prefix.series,Prefix.starts,single_zero_one,apply_ite φ,ite_mul]

theorem rename_unit (g : ι → Δ) (σ : ι ≃ ι) :
    IsUnit (Prefix.polynomial g (fun i => [σ i])) := by
  apply Matrix.mulVec_surjective_iff_isUnit.mp
  intro y
  refine ⟨y ∘ σ.symm,?_⟩
  funext i
  rw [Matrix.mulVec_apply_eq_sum]
  simp [Prefix.polynomial,Prefix.series,Prefix.starts,single_zero_one,ite_mul]

def relabel (φ : Laurent Δ →+* F) (g : ι → Δ) (u v : List ι) (σ : ι ≃ ι) :
    Transfer φ g (fun i => [σ i]) u v (u.map σ.symm) (v.map σ.symm) where
  T := rename σ
  valid d hd := by
    obtain ⟨hd,c,e,hu,hv⟩ := hd
    refine ⟨?_,c,e,rename_path σ _ _ _ _ _ hu,rename_path σ _ _ _ _ _ hv⟩
    intro i
    simpa [rename,labels,next,Prefix.gain] using hd (σ i)
  forward d _ := by
    rw [rename_action]
    funext i
    simp [rename,cochain,labels,next,Prefix.gain]
  dual d _ x := by
    rw [rename_action]
    exact Equiv.sum_comp σ (fun i => x i * cycle d i)
  rows := by
    rintro ⟨i,b⟩
    exact ⟨(σ i,b),1,Subgroup.one_mem _,fun _ _ => (one_mul _).symm⟩

omit [Fintype ι] in
theorem word_unimodular (a b j : ι) (hab : a ≠ b) (hj : j = a ∨ j = b) :
    Unimodular (word a b j) := by
  rcases hj with rfl | rfl
  · exact elementary_unimodular j b hab _ (by intro i hi; simp [word,hi]) (.inr (by simp [word]))
  · exact elementary_unimodular j a hab.symm _ (by intro i hi; simp [word,hi]) (.inl (by simp [word]))

inductive Moves : List ι → List ι → List ι → List ι → (ι → List ι) → Prop
  | rename (u v : List ι) (σ : ι ≃ ι) :
      Moves u v (u.map σ.symm) (v.map σ.symm) (fun i => [σ i])
  | tr {a b : ι} {t s l : List ι} (ht : (t ++ [a]).Nodup)
      (hs : (s ++ a :: (l ++ [b])).Nodup) :
      Moves (t ++ [a]) (s ++ a :: (l ++ [b])) (t ++ [a]) (s ++ a :: b :: l) (word a b b)
  | br {a b : ι} {t s l : List ι} (ht : (t ++ b :: (l ++ [a])).Nodup) (hs : (s ++ [b]).Nodup) :
      Moves (t ++ b :: (l ++ [a])) (s ++ [b]) (t ++ b :: a :: l) (s ++ [b]) (word a b a)
  | tl {a b : ι} {t s l : List ι} (ht : (a :: t).Nodup) (hs : (b :: (l ++ a :: s)).Nodup) :
      Moves (a :: t) (b :: (l ++ a :: s)) (a :: t) (l ++ b :: a :: s) (word a b b)
  | bl {a b : ι} {t s l : List ι} (ht : (a :: (l ++ b :: t)).Nodup) (hs : (b :: s).Nodup) :
      Moves (a :: (l ++ b :: t)) (b :: s) (l ++ a :: b :: t) (b :: s) (word a b a)
  | comp {u v u' v' u'' v'' : List ι} {w w' : ι → List ι} :
      Moves u v u' v' w → Moves u' v' u'' v'' w' →
        Moves u v u'' v'' (fun i => (w' i).flatMap w)

variable {u v u' v' : List ι} {w : ι → List ι}

omit [Fintype ι] in
theorem Moves.unimodular (m : Moves u v u' v' w) : Unimodular w := by
  induction m with
  | rename u v σ => exact relabel_unimodular σ
  | tr ht hs => exact word_unimodular _ _ _ (slide_ne hs) (.inr rfl)
  | br ht hs => exact word_unimodular _ _ _ (slide_ne ht).symm (.inl rfl)
  | tl ht hs =>
    exact word_unimodular _ _ _ (fun h => (List.nodup_cons.mp hs).1 (by simp [← h])) (.inr rfl)
  | bl ht hs =>
    exact word_unimodular _ _ _ (fun h => (List.nodup_cons.mp ht).1 (by simp [h])) (.inl rfl)
  | comp _ _ ih ih' => exact ih.comp ih'

theorem Moves.unit (m : Moves u v u' v' w) (g : ι → Δ) :
    IsUnit (Prefix.polynomial g w) := by
  induction m generalizing g with
  | rename u v σ => exact rename_unit g σ
  | tr ht hs => exact step_unit _ _ _ _ (slide_ne hs) (.inr rfl)
  | br ht hs => exact step_unit _ _ _ _ (slide_ne ht).symm (.inl rfl)
  | tl ht hs =>
    exact step_unit _ _ _ _ (fun h => (List.nodup_cons.mp hs).1 (by simp [← h])) (.inr rfl)
  | bl ht hs =>
    exact step_unit _ _ _ _ (fun h => (List.nodup_cons.mp ht).1 (by simp [h])) (.inl rfl)
  | comp _ _ ih ih' =>
    rw [Prefix.polynomial_substitution]
    exact (ih' _).mul (ih _)

theorem Moves.B_unit (m : Moves u v u' v' w) (φ : Laurent Δ →+* F) (g : ι → Δ) :
    IsUnit (B φ g w) := (m.unit g).map φ.mapMatrix

theorem Moves.transfer (m : Moves u v u' v' w) (φ : Laurent Δ →+* F) (g : ι → Δ) :
    Nonempty (Transfer φ g w u v u' v') := by
  induction m generalizing g with
  | rename u v σ => exact ⟨relabel φ g u v σ⟩
  | tr ht hs => exact ⟨topRight φ g ht hs⟩
  | br ht hs => exact ⟨bottomRight φ g ht hs⟩
  | tl ht hs => exact ⟨topLeft φ g ht hs⟩
  | bl ht hs => exact ⟨bottomLeft φ g ht hs⟩
  | comp _ _ ih ih' => exact ⟨(ih g).some.comp (ih' _).some⟩

end IET.Slide

end

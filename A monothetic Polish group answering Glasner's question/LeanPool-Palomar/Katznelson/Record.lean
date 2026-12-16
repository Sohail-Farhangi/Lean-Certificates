module
public import Katznelson.Quantize

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ} (H : Rows n M s)

def Cloud (j : Fin n) (z : H.Seed P) (U R : ℕ) (x : H.Frame) :=
  ∃ i : Fin n, j.val ≤ i.val ∧ ∃ d : Displacements n U, ∀ q : Fin P × Bool,
    ‖H.osc z i x (decode d) q‖ ≤ R

def Edge (j : Fin n) (z : H.Seed P) (U R : ℕ) (x y : H.Frame) (e : ℤ) :=
  H.Cloud j z U R x ∧ H.Cloud j z U R y ∧
    ∃ a : Move n, (H.Transit x y a ∧ e = lead a j) ∨ (H.Transit y x a ∧ e = -lead a j)

variable {j : Fin n} {z : H.Seed P}

theorem edge_bound (x y : H.Frame) (e : ℤ) (h : H.Edge j z U R x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,a,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h <;> simpa using lead_bound a j

theorem edge_rev (x y : H.Frame) (e : ℤ) (h : H.Edge j z U R x y e) :
    H.Edge j z U R y x (-e) := by
  obtain ⟨hx,hy,a,h⟩ := h
  refine ⟨hy,hx,a,?_⟩
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inr ⟨h,rfl⟩
  exact .inl ⟨h,neg_neg _⟩

theorem track_edge (hm : 0 < M) {x y : H.Frame} {e : ℤ} (h : H.Edge j z U R x y e)
    {b : Bool} {v : H.V} {w : Fin M → Digit M} {t : ℕ}
    (hv : H.Tracks b x v w t) :
    ∃ (a : H.Letter) (r : Digit M), e = H.change j a ∧
      H.Tracks b y (v + H.motion a) (H.adjust a r w) (t+1) := by
  have ht : allowance M t ≤ allowance M (t+1) := by
    rw [allowance_succ]
    exact le_add_of_nonneg_right (by unfold grain; positivity)
  obtain ⟨_,_,a,h⟩ := h
  rcases a with _|i
  · rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact H.track_side hm h hv j
    simpa [lead] using H.track_side hm (H.side_rev h) hv j
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine ⟨.inl (true,i),0,rfl,fun l => ?_⟩
    obtain ⟨he,hw⟩ := (show H.Main x y i from h) b
    simpa [he,hw,motion,mark,adjust] using
      ((hv l).map (fun u => u + H.push i l)).mono ht
  refine ⟨.inl (false,i),0,rfl,fun l => ?_⟩
  obtain ⟨he,hw⟩ := (show H.Main y x i from h) b
  simpa [he,hw,motion,mark,adjust] using
    ((hv l).map (fun u => u + -H.push i l)).mono ht

theorem many_full (x : H.Frame) :
    ∃ b, M ≤ 2 * (univ.filter (fun l => x.w b l = 1)).card := by
  let A (b : Bool) := univ.filter (fun l => x.w b l = 1)
  have hu : A true ∪ A false = univ := by
    apply eq_univ_of_forall
    intro l
    obtain ⟨b,h⟩ := x.cover l
    cases b <;> simp [A,h]
  have hc := card_union_le (A true) (A false)
  rw [hu,card_univ,Fintype.card_fin] at hc
  by_cases h : M ≤ 2*(A true).card
  · exact ⟨true,h⟩
  exact ⟨false,show M ≤ 2*(A false).card by omega⟩

theorem record (hm : 0 < M) {f : ℕ → H.Frame} {d : ℕ → ℤ}
    (h : Travels (H.Edge j z U R) f d N) (b : Bool) :
    ∃ (v : ℕ → H.V) (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M),
      H.Follows j v d a ∧ (∀ l, (f 0).w b l = 1 → luminance (w l) = 1) ∧
        ∀ t ≤ N, H.Tracks b (f t) (v t) (H.replay w a r t) t := by
  choose w hw using fun l => quantize hm _ ((f 0).bounds b l)
  have start : H.Tracks b (f 0) ((f 0).v b) w 0 :=
    fun l => ⟨(hw l).1.trans (allowance_low _ _),fun hn => (hn rfl).elim⟩
  let : Nonempty H.Letter := ⟨.inr ⟨⟨0,hm⟩,0⟩⟩
  choose! a r hr using fun (t : ℕ) (ht : t < N) (u : H.V) (v : Fin M → Digit M)
    (hv : H.Tracks b (f t) u v t) => H.track_edge hm (h t ht) hv
  let step (t : ℕ) (p : H.V × (Fin M → Digit M)) :=
    (p.1 + H.motion (a t p.1 p.2), H.adjust (a t p.1 p.2) (r t p.1 p.2) p.2)
  let g : ℕ → H.V × (Fin M → Digit M) := Nat.rec ((f 0).v b,w) step
  have ok (t : ℕ) (ht : t ≤ N) : H.Tracks b (f t) (g t).1 (g t).2 t := by
    induction t with
    | zero => exact start
    | succ t ih => exact (hr t ht _ _ (ih (Nat.le_of_succ_le ht))).2
  let A : Fin N → H.Letter := fun t => a t (g t).1 (g t).2
  let B : Fin N → Digit M := fun t => r t (g t).1 (g t).2
  refine ⟨fun t => (g t).1,w,A,B,fun t => ⟨rfl,(hr t t.isLt _ _ (ok t t.isLt.le)).1⟩,
    fun l => (hw l).2,fun t ht => ?_⟩
  have he : H.replay w A B t = (g t).2 := by
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [replay,dite_eq_left (show t < N from ht),ih (by omega)]
      rfl
  rw [he]
  exact ok t ht

end Katznelson.FiniteRotation.Rows
end

module
public import Katznelson.Atlas
public import Katznelson.Phase

/-! A bounded number of charts. A single test channel suffices on a positive proportion of the initial rows. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
open Classical


variable {n M s N J U P R : ℕ} (H : Rows n M s)

abbrev Cell := (Bool × Label) × (Bool × Label)

structure Board64 where
  p : Cell → H.Frame
  cover : ∀ l, ∃ b, (p b).w true l = 1

def Zone (j : Fin n) (z : H.Seed P) (U R : ℕ) (x : H.Board64) :=
  ∃ i : Fin n, j.val ≤ i.val ∧ ∃ d : Displacements n U, ∀ q : Fin P × Cell,
    ‖H.osc z i (x.p q.2) (decode d) (q.1,true)‖ ≤ R

def dummy (x : H.Frame) (v : H.V) : H.Frame where
  v := fun b => if b then x.v true else v
  w := fun b => if b then x.w true else fun _ => 1
  bounds := fun b l => by cases b <;> simp [x.bounds]
  cover := fun _ => ⟨false,rfl⟩

def Live (x y : H.Frame) (a : Move n) : Prop :=
  match a with
  | none => H.Side (H.dummy x 0) (H.dummy y 0)
  | some i => H.Main x y i

def Step64 (j : Fin n) (z : H.Seed P) (U R : ℕ) (x y : H.Board64) (e : ℤ) :=
  H.Zone j z U R x ∧ H.Zone j z U R y ∧
    ∃ a : Move n, ((∀ b, H.Live (x.p b) (y.p b) a) ∧ e = lead a j) ∨ ((∀ b, H.Live (y.p b) (x.p b) a) ∧ e = -lead a j)

variable {j : Fin n} {z : H.Seed P}

theorem step64_bound (x y : H.Board64) (e : ℤ) (h : H.Step64 j z U R x y e) : |e| ≤ 1 := by
  obtain ⟨_,_,a,⟨_,rfl⟩|⟨_,rfl⟩⟩ := h <;> simpa using lead_bound a j

theorem step64_rev (x y : H.Board64) (e : ℤ) (h : H.Step64 j z U R x y e) :
    H.Step64 j z U R y x (-e) := by
  obtain ⟨hx,hy,a,h⟩ := h
  refine ⟨hy,hx,a,?_⟩
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · exact .inr ⟨h,rfl⟩
  exact .inl ⟨h,neg_neg _⟩

theorem track64 (hm : 0 < M) {x y : H.Board64} {e : ℤ} (h : H.Step64 j z U R x y e)
    {b : Cell} {v : H.V} {w : Fin M → Digit M} {t : ℕ}
    (hv : H.Tracks true (x.p b) v w t) :
    ∃ (a : H.Letter) (r : Digit M), e = H.change j a ∧
      H.Tracks true (y.p b) (v + H.motion a) (H.adjust a r w) (t+1) := by
  have ht : allowance M t ≤ allowance M (t+1) := by
    rw [allowance_succ]
    exact le_add_of_nonneg_right (by unfold grain; positivity)
  obtain ⟨_,_,a,h⟩ := h
  rcases a with _|i
  · rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
    · exact H.track_side (b := true) hm (show H.Side (H.dummy (x.p b) 0) (H.dummy (y.p b) 0) from h b) hv j
    simpa [lead] using! H.track_side (b := true) hm (H.side_rev (show H.Side (H.dummy (y.p b) 0) (H.dummy (x.p b) 0) from h b)) hv j
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine ⟨.inl (true,i),0,rfl,fun l => ?_⟩
    obtain ⟨he,hw⟩ := (show H.Main (x.p b) (y.p b) i from h b) true
    simpa [he,hw,motion,mark,adjust] using
      ((hv l).map (fun u => u + H.push i l)).mono ht
  refine ⟨.inl (false,i),0,rfl,fun l => ?_⟩
  obtain ⟨he,hw⟩ := (show H.Main (y.p b) (x.p b) i from h b) true
  simpa [he,hw,motion,mark,adjust] using
    ((hv l).map (fun u => u + -H.push i l)).mono ht

set_option maxRecDepth 4096 in
theorem many_cells (x : H.Board64) :
    ∃ b, M ≤ 64 * (univ.filter (fun l => (x.p b).w true l = 1)).card := by
  let A (b : Cell) := univ.filter (fun l => (x.p b).w true l = 1)
  obtain ⟨b,_,hb⟩ := exists_max_image univ (fun c => (A c).card) univ_nonempty
  refine ⟨b,?_⟩
  have hu : univ.biUnion A = univ := by
    apply eq_univ_of_forall
    intro l
    obtain ⟨c,h⟩ := x.cover l
    exact mem_biUnion.mpr ⟨c,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have hc := (card_biUnion_le (s := univ) (t := A)).trans
    (sum_le_sum (g := fun _ => (A b).card) (fun c h => hb c h))
  rw [hu,card_univ,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul] at hc
  simpa [A,show Fintype.card Cell = 64 by norm_num [Cell,Label]] using! hc

theorem record64 (hm : 0 < M) {f : ℕ → H.Board64} {d : ℕ → ℤ}
    (h : Travels (H.Step64 j z U R) f d N) (b : Cell) :
    ∃ (v : ℕ → H.V) (w : Fin M → Digit M) (a : Fin N → H.Letter) (r : Fin N → Digit M),
      H.Follows j v d a ∧ (∀ l, ((f 0).p b).w true l = 1 → luminance (w l) = 1) ∧
        ∀ t ≤ N, H.Tracks true ((f t).p b) (v t) (H.replay w a r t) t := by
  choose w hw using fun l => quantize hm _ (((f 0).p b).bounds true l)
  have start : H.Tracks true ((f 0).p b) (((f 0).p b).v true) w 0 :=
    fun l => ⟨(hw l).1.trans (allowance_low _ _),fun hn => (hn rfl).elim⟩
  let : Nonempty H.Letter := ⟨.inr ⟨⟨0,hm⟩,0⟩⟩
  choose! a r hr using fun (t : ℕ) (ht : t < N) (u : H.V) (v : Fin M → Digit M)
    (hv : H.Tracks true ((f t).p b) u v t) => H.track64 (b := b) hm (h t ht) hv
  let step (t : ℕ) (p : H.V × (Fin M → Digit M)) :=
    (p.1 + H.motion (a t p.1 p.2), H.adjust (a t p.1 p.2) (r t p.1 p.2) p.2)
  let g : ℕ → H.V × (Fin M → Digit M) := Nat.rec (((f 0).p b).v true,w) step
  have ok (t : ℕ) (ht : t ≤ N) : H.Tracks true ((f t).p b) (g t).1 (g t).2 t := by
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

module
public import Witness.Times

/-! A finite conjunction of phase tests at zero, with a common tolerance. -/
@[expose] public section
noncomputable section
namespace Witness
abbrev Phase := ℤ → ℝ

theorem rnd_bound (x : ℝ) : -(1 / 2 : ℝ) < x - rnd x ∧ x - rnd x ≤ 1/2 := by
  unfold rnd
  rw [Int.cast_neg]
  constructor <;> linarith [Int.floor_le (1/2 - x), Int.lt_floor_add_one (1/2 - x)]

theorem rnd_int (m : ℤ) : rnd (m : ℝ) = m := by
  unfold rnd
  rw [Int.floor_sub_intCast]
  norm_num

def Near (P : ℤ → Prop) : Prop :=
  ∃ H : Set Phase, H.Finite ∧ (∀ f ∈ H, Centered f) ∧ ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℤ, (∀ f ∈ H, |f n - rnd (f n)| < δ) → P n

namespace Near
variable {P Q : ℤ → Prop}
theorem always (h : ∀ n, P n) : Near P :=
  ⟨∅, Set.finite_empty, by simp, 1, one_pos, fun n _ => h n⟩

theorem mono (h : Near P) (f : ∀ n, P n → Q n) : Near Q := by
  obtain ⟨s, hs, ht, δ, hp, h⟩ := h
  exact ⟨s, hs, ht, δ, hp, fun n hn => f n (h n hn)⟩

theorem and (h : Near P) (k : Near Q) : Near (fun n => P n ∧ Q n) := by
  obtain ⟨s, hs, ht, δ, hp, h⟩ := h
  obtain ⟨t, he, hu, ε, hq, k⟩ := k
  exact ⟨s ∪ t, hs.union he, fun f hf => hf.elim (ht f) (hu f), min δ ε,
    lt_min hp hq, fun n hn =>
     ⟨h n fun g hg => (hn g (.inl hg)).trans_le (min_le_left _ _),
      k n fun g hg => (hn g (.inr hg)).trans_le (min_le_right _ _)⟩⟩

theorem test {f : Phase} (h : Centered f) {δ : ℝ} (hp : 0 < δ) :
    Near fun n => |f n - rnd (f n)| < δ :=
  ⟨{f}, Set.finite_singleton _, by simpa, δ, hp, fun n hn => hn f rfl⟩

theorem all {ι : Type} {s : Set ι} (hs : s.Finite) {P : ι → ℤ → Prop}
    (h : ∀ i ∈ s, Near (P i)) : Near (fun n => ∀ i ∈ s, P i n) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact always (by simp)
  | @insert a s ha hs ih =>
    have h' := (h a (Set.mem_insert _ _)).and (ih (fun i hi => h i (.inr hi)))
    exact h'.mono fun n hn i hi => hi.elim (fun e => e.symm ▸ hn.1) (hn.2 i)

end Near

/-- A finite-valued choice of functions, under finitely many phase tests. -/
def Fits (C : Phase → Prop) (f : Phase) : Prop :=
  ∃ s : Set Phase, s.Finite ∧ (∀ g ∈ s, C g) ∧ Near (fun n => ∃ g ∈ s, g n = f n)

namespace Fits
variable {C D E : Phase → Prop} {f g : Phase}

theorem one (h : C f) : Fits C f :=
  ⟨{f}, Set.finite_singleton _, by simpa, Near.always fun _ => ⟨f, rfl, rfl⟩⟩

theorem pair (hf : Fits C f) (hg : Fits D g) (op : ℝ → ℝ → ℝ)
    (hc : ∀ p q, C p → D q → E (fun n => op (p n) (q n))) :
    Fits E (fun n => op (f n) (g n)) := by
  obtain ⟨s, hs, ht, he⟩ := hf
  obtain ⟨t, hu, hv, hw⟩ := hg
  let u := fun (p q : Phase) (n : ℤ) => op (p n) (q n)
  refine ⟨Set.image2 u s t, hs.image2 u hu, ?_, (he.and hw).mono ?_⟩
  · rintro _ ⟨p, hp, q, hq, rfl⟩
    exact hc p q (ht p hp) (hv q hq)
  · rintro n ⟨⟨p, hp, e⟩, q, hq, e'⟩
    exact ⟨u p q, ⟨p, hp, q, hq, rfl⟩, congrArg₂ op e e'⟩

theorem bind (hf : Fits C f) (op : ℝ → ℝ)
    (hc : ∀ p, C p → Fits D (fun n => op (p n))) : Fits D (fun n => op (f n)) := by
  classical
  obtain ⟨s, hs, ht, he⟩ := hf
  have hp := fun (p : s) => hc p.val (ht p.val p.property)
  unfold Fits at hp
  choose t hfin hgood hnear using hp
  let _ := hs.fintype
  refine ⟨⋃ p, t p, Set.finite_iUnion hfin, ?_, ?_⟩
  · intro g hg
    obtain ⟨p, h⟩ := Set.mem_iUnion.mp hg
    exact hgood p g h
  · have a := Near.all (Set.finite_univ (α := s))
      (P := fun p n => ∃ r ∈ t p, r n = op (p.val n)) (fun p _ => hnear p)
    refine (he.and a).mono ?_
    rintro n ⟨⟨p,hp,e⟩,h⟩
    obtain ⟨r,hr,er⟩ := h ⟨p,hp⟩ trivial
    exact ⟨r, Set.mem_iUnion.mpr ⟨⟨p,hp⟩, hr⟩, er.trans (congrArg op e)⟩
end Fits
end Witness

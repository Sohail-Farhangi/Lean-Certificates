module

public import PMix.RauzyWidths
public import Mathlib.Data.List.Nodup
public import Mathlib.Tactic.Linarith

/-!
# Half-open exchanges in labelled row coordinates (§2)

The total length is arbitrary. This is needed because a first return
shortens the base without rescaling. For rows ordered by the identity and
a permutation, respectively, this definition agrees with `PMix.exchange`
on all real arguments.
-/

@[expose] public section
noncomputable section

open Set Finset

namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] {x y : α → ℝ} {i : α} {a b : List α}

def spanLen (l : List α) (x : α → ℝ) : ℝ := (l.map x).sum

/-- Sum up to, but not including, the indicated label. -/
def position : List α → (α → ℝ) → α → ℝ
  | [], _, _ => 0
  | j :: l, x, i => if i = j then 0 else x j + position l x i

def piece (l : List α) (x : α → ℝ) (i : α) :=
  Ico (position l x i) (position l x i + x i)

omit [DecidableEq α] in
theorem spanLen_append (a b : List α) (x : α → ℝ) :
    spanLen (a ++ b) x = spanLen a x + spanLen b x := by simp [spanLen]

omit [DecidableEq α] in
theorem spanLen_nonneg (a : List α) (hx : ∀ j, 0 < x j) : 0 ≤ spanLen a x := by
  unfold spanLen
  exact List.sum_nonneg fun z hz ↦ by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hz
    exact (hx j).le

omit [DecidableEq α] in
theorem spanLen_congr (h : ∀ j ∈ a, x j = y j) : spanLen a x = spanLen a y :=
  congrArg List.sum (List.map_congr_left h)

theorem position_congr (h : ∀ j ∈ a, x j = y j) (i : α) :
    position a x i = position a y i := by
  induction a with
  | nil => rfl
  | cons j a ih =>
    rw [position, position, h j List.mem_cons_self, ih (fun k hk ↦ h k (List.mem_cons_of_mem _ hk))]

theorem position_in (b : List α) (x : α → ℝ) (h : i ∈ a) :
    position (a ++ b) x i = position a x i := by
  induction a with
  | nil => simp at h
  | cons j a ih =>
    by_cases hji : i = j
    · simp [position, hji]
    · simp [position, hji, ih ((List.mem_cons.mp h).resolve_left hji)]

theorem position_out (b : List α) (x : α → ℝ) (h : i ∉ a) :
    position (a ++ b) x i = spanLen a x + position b x i := by
  induction a with
  | nil => simp [spanLen]
  | cons j a ih =>
    have hn : i ≠ j ∧ i ∉ a := by simpa using h
    simp [position, hn.1, ih hn.2, spanLen, add_assoc]

theorem position_at (b : List α) (x : α → ℝ) (h : i ∉ a) :
    position (a ++ i :: b) x i = spanLen a x := by
  rw [position_out _ _ h]
  simp [position]

theorem position_nonneg (a : List α) (i : α) (hx : ∀ j, 0 < x j) : 0 ≤ position a x i := by
  induction a with
  | nil => exact le_rfl
  | cons j a ih =>
    rw [position]
    split
    · exact le_rfl
    · exact add_nonneg (hx _).le ih

theorem piece_unique {t : ℝ} {i j : α} (hx : ∀ k, 0 < x k)
    (hi : t ∈ piece a x i) (hj : t ∈ piece a x j) (him : i ∈ a) (hjm : j ∈ a) : i = j := by
  induction a generalizing t with
  | nil => simp at him
  | cons k a ih =>
    rw [piece, Set.mem_Ico, position] at hi hj
    by_cases hik : i = k
    · by_contra hij
      have hjk : j ≠ k := by exact fun h ↦ hij (hik.trans h.symm)
      rw [ite_eq_left hik, hik] at hi
      rw [ite_eq_right hjk] at hj
      linarith [position_nonneg a j hx]
    by_cases hjk : j = k
    · rw [ite_eq_right hik] at hi
      rw [ite_eq_left hjk, hjk] at hj
      linarith [position_nonneg a i hx]
    rw [ite_eq_right hik] at hi
    rw [ite_eq_right hjk] at hj
    apply ih (t := t - x k) _ _ ((List.mem_cons.mp him).resolve_left hik)
      ((List.mem_cons.mp hjm).resolve_left hjk)
    · rw [piece, Set.mem_Ico]; constructor <;> linarith
    · rw [piece, Set.mem_Ico]; constructor <;> linarith

theorem piece_exists {t : ℝ} (ha : a.Nodup) (ht : t ∈ Ico 0 (spanLen a x)) :
    ∃ i ∈ a, t ∈ piece a x i := by
  induction a generalizing t with
  | nil => simp [spanLen] at ht
  | cons j a ih =>
    obtain ⟨hn,ha⟩ := List.nodup_cons.mp ha
    have hu : spanLen (j :: a) x = x j + spanLen a x := by simp [spanLen]
    rw [Set.mem_Ico, hu] at ht
    rcases lt_or_ge t (x j) with h|h
    · exact ⟨j,List.mem_cons_self, by simpa [piece,position] using And.intro ht.1 h⟩
    obtain ⟨i,hi,hit⟩ := ih ha (t := t - x j) (by rw [Set.mem_Ico]; constructor <;> linarith)
    have hne : i ≠ j := fun he ↦ hn (he ▸ hi)
    refine ⟨i,List.mem_cons_of_mem _ hi,?_⟩
    rw [piece, Set.mem_Ico] at hit
    rw [piece, Set.mem_Ico, position, ite_eq_right hne]
    constructor <;> linarith

variable [Fintype α] {p : Rows α} {t : ℝ}

def base (x : α → ℝ) : Set ℝ := Ico 0 (∑ i, x i)

def Rows.iet (p : Rows α) (x : α → ℝ) (t : ℝ) : ℝ := by
  classical
  exact ∑ i, (piece p.top x i).indicator (fun u ↦ u + (position p.bottom x i -
    position p.top x i)) t

theorem spanLen_full (ha : a.Nodup) (hf : ∀ j, j ∈ a) (x : α → ℝ) :
    spanLen a x = ∑ i, x i := by
  have he : a.toFinset = Finset.univ := by ext; simp [hf]
  rw [spanLen, ← List.sum_toFinset x ha, he]

theorem piece_subset_base (ha : a.Nodup) (hf : ∀ j, j ∈ a)
    (hx : ∀ j, 0 < x j) (i : α) : piece a x i ⊆ base x := by
  have he := spanLen_full ha hf x
  obtain ⟨b,c,rfl,hn⟩ := List.eq_append_cons_of_mem (hf i)
  have hl : spanLen (b ++ i :: c) x = spanLen b x + (x i + spanLen c x) := by
    simp [spanLen]
  rw [hl] at he
  rw [piece, base, position_at _ _ hn]
  exact Ico_subset_Ico (spanLen_nonneg _ hx) (by linarith [spanLen_nonneg c hx])

theorem Rows.Valid.top_cover (hp : p.Valid) (ht : t ∈ base x) : ∃ i, t ∈ piece p.top x i := by
  rw [base, ← spanLen_full hp.1 (fun j ↦ (hp.2.2 j).1)] at ht
  obtain ⟨i,_,hi⟩ := piece_exists hp.1 ht
  exact ⟨i,hi⟩

theorem Rows.Valid.iet_apply (hp : p.Valid) (hx : ∀ j, 0 < x j) (ht : t ∈ piece p.top x i) :
    p.iet x t = t + (position p.bottom x i - position p.top x i) := by
  rw [Rows.iet, sum_eq_single i, indicator_of_mem ht]
  · exact fun j _ hji ↦ indicator_of_notMem (fun hj ↦ hji
      (piece_unique hx hj ht (hp.2.2 j).1 (hp.2.2 i).1)) _
  · simp

theorem Rows.Valid.iet_offset (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (i : α) {u : ℝ} (hu : u ∈ Ico 0 (x i)) :
    p.iet x (position p.top x i + u) = position p.bottom x i + u := by
  rw [hp.iet_apply (i := i) hx]
  · ring
  · rw [Set.mem_Ico] at hu
    rw [piece, Set.mem_Ico]
    constructor <;> linarith

theorem Rows.Valid.iet_mem (hp : p.Valid) (hx : ∀ j, 0 < x j)
    (ht : t ∈ piece p.top x i) : p.iet x t ∈ base x := by
  refine piece_subset_base hp.2.1 (fun j ↦ (hp.2.2 j).2) hx i ?_
  rw [hp.iet_apply hx ht, piece, Set.mem_Ico]
  rw [piece, Set.mem_Ico] at ht
  constructor <;> linarith

section Rank

variable {d : ℕ} {a : List (Fin d)} {p : Rows (Fin d)}

/-- For a row sorted by a rank permutation, the left endpoint coincides
with the cut used by the original exchange definition. -/
theorem position_eq_cut (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (ha : a.Nodup) (hf : ∀ j, j ∈ a) (hs : a.Pairwise (fun i j ↦ π i < π j))
    (i : Fin d) : position a x i = cut π x i := by
  obtain ⟨b,c,rfl,hn⟩ := List.eq_append_cons_of_mem (hf i)
  obtain ⟨_,hu,hbc⟩ := List.pairwise_append.mp hs
  have he : b.toFinset = Finset.univ.filter (fun j ↦ π j < π i) := by
    ext j
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun hj ↦ hbc j hj i List.mem_cons_self
    · intro hj
      rcases List.mem_append.mp (hf j) with hb|hc
      · exact hb
      rcases List.mem_cons.mp hc with h|h
      · exact (hj.ne (congrArg π h)).elim
      · exact (hj.not_gt ((List.pairwise_cons.mp hu).1 j h)).elim
  rw [position_at _ _ hn, spanLen, ← List.sum_toFinset _ (List.nodup_append'.mp ha).1, he]
  rfl

theorem Rows.Valid.iet_eq_exchange (hp : p.Valid) (π : Equiv.Perm (Fin d)) (x : Fin d → ℝ)
    (ht : p.top.Pairwise (· < ·)) (hb : p.bottom.Pairwise (fun i j ↦ π i < π j)) :
    p.iet x = exchange π x := by
  have htop := position_eq_cut 1 x hp.1 (fun j ↦ (hp.2.2 j).1) ht
  have hbot := position_eq_cut π x hp.2.1 (fun j ↦ (hp.2.2 j).2) hb
  funext t
  simp only [Rows.iet, piece, exchange, src, offset, htop, hbot]

end Rank

end PMix.Rauzy

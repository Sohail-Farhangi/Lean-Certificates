module

public import PMix.RauzyCuts

/-!
# One Rauzy move is a first return (§2)

On every new interval except the loser's, one iterate suffices. A point
of the new loser visits the two old intervals in order loser–winner
for a top win and winner–loser for a bottom win. Its intermediate point
runs over the entire discarded interval, preserving its offset from the
left endpoint. All the identities here are pointwise on half-open sets.
-/

@[expose] public section
noncomputable section

open Set
namespace PMix.Rauzy

variable {α : Type*} [DecidableEq α] [Fintype α] {p q : Rows α} {e : Arrow α}
  {x y : α → ℝ} {t u : ℝ} {i : α}

def Arrow.height (e : Arrow α) (i : α) : ℕ := if i = e.loser then 2 else 1

def Arrow.entry (e : Arrow α) : α :=
  match e.side with
  | .top => e.loser
  | .bottom => e.winner

def Arrow.exit (e : Arrow α) : α :=
  match e.side with
  | .top => e.winner
  | .bottom => e.loser

def Arrow.label (e : Arrow α) (i : α) (k : ℕ) : α :=
  if i = e.loser then (if k = 0 then e.entry else e.exit) else i

omit [Fintype α] in
theorem piece_offset (l : List α) (x : α → ℝ) (i : α) (hu : u ∈ Ico 0 (x i)) :
    position l x i + u ∈ piece l x i :=
  ⟨le_add_of_nonneg_right hu.1, add_lt_add_right hu.2 _⟩

omit [Fintype α] in
theorem piece_offset_iff {l : List α} :
    t ∈ piece l x i ↔ t - position l x i ∈ Ico 0 (x i) := by
  rw [piece, mem_Ico, mem_Ico]
  constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem Step.regular_pass (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hi : i ≠ e.loser) (ht : t ∈ piece q.top y i) :
    t ∈ piece p.top x i ∧ p.iet x t = q.iet y t := by
  have hc := h.cuts hp hw
  have hw' := hc.win i
  have hl' := hc.lose i hi
  have he : position q.top y i = position p.top x i ∧
      position q.bottom y i = position p.bottom x i := by
    cases hs : e.side
    · rw [hs] at hw' hl'
      exact ⟨hw',hl'⟩
    · rw [hs] at hw' hl'
      exact ⟨hl',hw'⟩
  have hy : y i ≤ x i := by
    rcases eq_or_ne i e.winner with hh|hh
    · rw [hh, hw.2.2.1]
      exact sub_le_self _ (hw.1 _).le
    · exact (hw.2.2.2 i hh).le
  have ht' : t ∈ piece p.top x i := by
    rw [piece, he.1] at ht
    exact ⟨ht.1, ht.2.trans_le (add_le_add_right hy _)⟩
  refine ⟨ht',?_⟩
  rw [hp.iet_apply hw.1 ht', (h.valid hp).iet_apply (h.width_iff.mp hw).1 ht, he.1, he.2]

/-- The second level starts at the new right endpoint. The parameter
u is the distance from the left endpoint on all three visits. -/
theorem Step.loser_offset (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (hu : u ∈ Ico 0 (y e.loser)) :
    position q.top y e.loser + u ∈ piece p.top x e.entry ∧
    p.iet x (position q.top y e.loser + u) = (∑ j, y j) + u ∧
    (∑ j, y j) + u ∈ piece p.top x e.exit ∧
    p.iet x ((∑ j, y j) + u) = position q.bottom y e.loser + u := by
  have hc := h.cuts hp hw
  have h₁ := hc.win e.loser
  have h₂ := hc.win_tail
  have h₃ := hc.lose_tail
  have h₄ := hc.moved
  have hz : u ∈ Ico 0 (x e.loser) := hw.2.2.2 _ h.1.symm ▸ hu
  have hw' : y e.winner + u ∈ Ico 0 (x e.winner) := by
    rw [mem_Ico] at hz ⊢
    exact ⟨add_nonneg ((h.width_iff.mp hw).1 _).le hz.1,
      by linarith only [hz.2,hw.2.2.1]⟩
  cases hs : e.side
  · simp only [hs, Rows.winning, Rows.losing, Arrow.entry, Arrow.exit] at h₁ h₂ h₃ h₄ ⊢
    rw [h₁, hp.iet_offset hw.1 e.loser hz, h₃, h₄, ← h₂, add_assoc, add_assoc]
    exact ⟨piece_offset _ _ _ hz,rfl,piece_offset _ _ _ hw',
      hp.iet_offset hw.1 e.winner hw'⟩
  · simp only [hs, Rows.winning, Rows.losing, Arrow.entry, Arrow.exit] at h₁ h₂ h₃ h₄ ⊢
    rw [h₄, add_assoc, hp.iet_offset hw.1 e.winner hw',
      ← add_assoc (position p.bottom x e.winner), h₂, ← h₃, h₁]
    exact ⟨piece_offset _ _ _ hw',rfl,piece_offset _ _ _ hz,
      hp.iet_offset hw.1 e.loser hz⟩

theorem Step.loser_pass (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ht : t ∈ piece q.top y e.loser) :
    t ∈ piece p.top x e.entry ∧ p.iet x t ∉ base y ∧
    p.iet x t ∈ piece p.top x e.exit ∧ p.iet x (p.iet x t) = q.iet y t := by
  have hu := piece_offset_iff.mp ht
  obtain ⟨ha,hb,hc,hd⟩ := h.loser_offset hp hw hu
  have he := (h.valid hp).iet_offset (h.width_iff.mp hw).1 e.loser hu
  have harg : position q.top y e.loser + (t - position q.top y e.loser) = t := by ring
  rw [harg] at ha hb he
  rw [hb,hd,he]
  exact ⟨ha,fun hm ↦ hm.2.not_ge (le_add_of_nonneg_right hu.1),hc,rfl⟩

/-- A pointwise first-return certificate, stating the time as well as
the value of the induced map. -/
def FirstReturn (T : ℝ → ℝ) (B : Set ℝ) (t : ℝ) (n : ℕ) (v : ℝ) : Prop :=
  t ∈ B ∧ 0 < n ∧ T^[n] t = v ∧ v ∈ B ∧
    ∀ k : ℕ, 0 < k → k < n → T^[k] t ∉ B

theorem Step.tower (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ht : t ∈ piece q.top y i) :
    FirstReturn (p.iet x) (base y) t (e.height i) (q.iet y t) ∧
    ∀ k : ℕ, k < e.height i → (p.iet x)^[k] t ∈ piece p.top x (e.label i k) := by
  have hq := h.valid hp
  have hy := (h.width_iff.mp hw).1
  have ht₀ := piece_subset_base hq.1 (fun j ↦ (hq.2.2 j).1) hy i ht
  have ht₁ := hq.iet_mem hy ht
  by_cases hi : i = e.loser
  · subst i
    obtain ⟨ha,hb,hc,hd⟩ := h.loser_pass hp hw ht
    simp only [Arrow.height, Arrow.label, ite_true]
    refine ⟨⟨ht₀,by decide,hd,ht₁,?_⟩,?_⟩
    · intro k hk hk'
      obtain rfl : k = 1 := by omega
      exact hb
    · intro k hk
      rcases (show k = 0 ∨ k = 1 by omega) with rfl|rfl
      · exact ha
      · exact hc
  · obtain ⟨ha,hb⟩ := h.regular_pass hp hw hi ht
    simp only [Arrow.height, Arrow.label, ite_eq_right hi]
    refine ⟨⟨ht₀,by decide,hb,ht₁,fun k hk hk' ↦ by omega⟩,?_⟩
    intro k hk
    obtain rfl : k = 0 := by omega
    exact ha

theorem Step.first_return (h : Step p e q) (hp : p.Valid) (hw : WidthStep e x y)
    (ht : t ∈ base y) :
    ∃ n : ℕ, FirstReturn (p.iet x) (base y) t n (q.iet y t) := by
  obtain ⟨i,hi⟩ := (h.valid hp).top_cover ht
  exact ⟨_,(h.tower hp hw hi).1⟩

end PMix.Rauzy

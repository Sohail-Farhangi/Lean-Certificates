module
public import Katznelson.Atlas
public import Katznelson.WeightedSignal

/-! The film_level field. Instead of a shortest-path metric, thicken
small-vector tests by sixteen per step and enlarge the label range
by one. This produces an integer-valued 1-Lipschitz envelope. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.Frame} {a : Move n}

def film_Dim (z : H.Seed P) (D L : ℕ) (x : H.Frame) (i : Fin n) (h : ℕ) :=
  ∃ d : Fin n → ℤ, (∀ j, |d j| ≤ (D:ℤ)+h) ∧
    ∀ q : Fin P × Bool, ‖H.osc z i x d q‖ ≤ (L:ℝ)+16*h

theorem film_step_norm (h : H.Transit x y a) (i : Fin n) (d d' : Fin n → ℤ)
    (he : ∀ j, d' j = d j + lead a j) (q : Fin P × Bool) :
    |‖H.osc z i y d' q‖ - ‖H.osc z i x d q‖| ≤ 16 := by
  have hh := (abs_norm_sub_norm_le _ _).trans (H.osc_step z h i d d' he q)
  rwa [norm_mul,ch_norm,one_mul] at hh

theorem film_dim_next {i : Fin n} {u : ℕ} (h : H.Transit x y a) (hx : H.film_Dim z D L x i u) :
    H.film_Dim z D L y i (u+1) := by
  obtain ⟨d,hd,he⟩ := hx
  refine ⟨fun j => d j + lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_add_le _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.film_step_norm (z := z) h i d (fun j => d j + lead a j)
    (fun _ => rfl) q)).2
  push_cast
  linarith [he q]

theorem film_dim_prev {i : Fin n} {u : ℕ} (h : H.Transit x y a) (hy : H.film_Dim z D L y i u) :
    H.film_Dim z D L x i (u+1) := by
  obtain ⟨d,hd,he⟩ := hy
  refine ⟨fun j => d j - lead a j,fun j => ?_,fun q => ?_⟩
  · apply (abs_sub _ _).trans
    rw [Nat.cast_add,Nat.cast_one,← add_assoc]
    exact add_le_add (hd j) (lead_bound a j)
  have hh := (abs_le.mp (H.film_step_norm (z := z) h i (fun j => d j - lead a j) d
    (fun j => (sub_add_cancel _ _).symm) q)).1
  push_cast
  linarith [he q]

def film_Scored (z : H.Seed P) (B D L : ℕ) (x : H.Frame) (v : ℕ) :=
  v = 0 ∨ ∃ (i : Fin n) (u : ℕ), v+u = (i.val+1)*B ∧ H.film_Dim z D L x i u

def film_scores (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :=
  (range (n*B+1)).filter (H.film_Scored z B D L x)

theorem film_scored (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :
    (H.film_scores z B D L x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Or.inl rfl⟩⟩

def film_score (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :=
  (H.film_scores z B D L x).max' (H.film_scored z B D L x)

theorem film_score_ok (z : H.Seed P) (B D L : ℕ) (x : H.Frame) :
    H.film_score z B D L x ≤ n*B ∧ H.film_Scored z B D L x (H.film_score z B D L x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (max'_mem _ (H.film_scored z B D L x))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr),hs⟩

theorem film_charged {i : Fin n} {u : ℕ} (hx : H.film_Dim z D L x i u) (B : ℕ) :
    (i.val+1)*B ≤ H.film_score z B D L x + u := by
  have hb := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
  by_cases hu : (i.val+1)*B ≤ u
  · omega
  have he : (i.val+1)*B-u ∈ H.film_scores z B D L x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨i,u,by omega,hx⟩⟩
  have hv : (i.val+1)*B-u ≤ H.film_score z B D L x := le_max' _ _ he
  omega

theorem film_score_step (z : H.Seed P) (B D L : ℕ) (h : H.Transit x y a) :
    H.film_score z B D L y ≤ H.film_score z B D L x + 1 ∧
    H.film_score z B D L x ≤ H.film_score z B D L y + 1 := by
  constructor
  · rcases (H.film_score_ok z B D L y).2 with h₀|⟨i,u,he,hy⟩
    · omega
    have := H.film_charged (H.film_dim_prev h hy) B
    omega
  rcases (H.film_score_ok z B D L x).2 with h₀|⟨i,u,he,hx⟩
  · omega
  have := H.film_charged (H.film_dim_next h hx) B
  omega

def film_level (z : H.Seed P) (B D L : ℕ) (x : H.Frame) := (H.film_score z B D L x:ℝ)/B

theorem film_level_high (hb : 0 < B) : H.film_level z B D L x ≤ n := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < B)).mpr
  exact_mod_cast (H.film_score_ok z B D L x).1

theorem film_level_step (z : H.Seed P) (D L : ℕ) (h : H.Transit x y a) (hb : 0 < B) :
    |H.film_level z B D L y - H.film_level z B D L x| ≤ 1/(B:ℝ) := by
  obtain ⟨h₁,h₂⟩ := H.film_score_step z B D L h
  have h₁' : (H.film_score z B D L y:ℝ) ≤ H.film_score z B D L x + (1:ℝ) := by exact_mod_cast h₁
  have h₂' : (H.film_score z B D L x:ℝ) ≤ H.film_score z B D L y + (1:ℝ) := by exact_mod_cast h₂
  rw [film_level,film_level,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < B)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

theorem film_earlier (hb : 0 < B) {j : Fin n} (hx : j.val < H.film_level z B D L x) :
    H.Cloud j z (D+n*B) (L+16*(n*B)) x := by
  have ht : j.val*B < H.film_score z B D L x := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  rcases (H.film_score_ok z B D L x).2 with h₀|⟨i,u,he,d,hd,hu⟩
  · omega
  have h₁ : j.val ≤ i.val := by
    by_contra! ha
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from ha)
    omega
  have h₂ : u ≤ n*B := by
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    omega
  obtain ⟨e,hd'⟩ := encode (U := D+n*B) d (by intro t; specialize hd t; omega)
  refine ⟨i,h₁,e,fun q => ?_⟩
  rw [hd']
  apply (hu q).trans
  push_cast
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (by exact_mod_cast h₂ : (u:ℝ) ≤ n*(B:ℝ)) (by norm_num)) _

theorem film_lower (hb : 0 < B) {i : Fin n} (hx : H.film_level z B D L x < (i.val:ℝ)+1)
    (d : Fin n → ℤ) (hd : ∀ j, |d j| ≤ (D:ℤ)) :
    (L:ℝ) < ‖H.osc z i x d‖ := by
  by_contra! he
  have ht : H.film_score z B D L x < (i.val+1)*B := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  have hf : H.film_Dim z D L x i 0 :=
    ⟨d,by simpa using hd,by simpa using (pi_norm_le_iff_of_nonneg (by positivity)).mp he⟩
  have := H.film_charged hf B
  omega

end Katznelson.FiniteRotation.Rows
end

module
public import Katznelson.Dim

/-! Integer scores for the gluing layers. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
variable {n M s N J U P R : ℕ}

open Classical
variable (H : Rows n M s) {B D L : ℕ} {z : H.Seed P} {x y : H.V} {a : Move n}

def Scored (z : H.Seed P) (B D L : ℕ) (x : H.V) (v : ℕ) :=
  v = 0 ∨ ∃ (i : Fin n) (u : ℕ), v+u = (i.val+1)*B ∧ H.Dim z D L x i u

def scores (z : H.Seed P) (B D L : ℕ) (x : H.V) :=
  (range (n*B+1)).filter (H.Scored z B D L x)

theorem scored (z : H.Seed P) (B D L : ℕ) (x : H.V) :
    (H.scores z B D L x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Or.inl rfl⟩⟩

def score (z : H.Seed P) (B D L : ℕ) (x : H.V) :=
  (H.scores z B D L x).max' (H.scored z B D L x)

theorem score_ok (z : H.Seed P) (B D L : ℕ) (x : H.V) :
    H.score z B D L x ≤ n*B ∧ H.Scored z B D L x (H.score z B D L x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (max'_mem _ (H.scored z B D L x))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr),hs⟩

theorem charged {i : Fin n} {u : ℕ} (hx : H.Dim z D L x i u) (B : ℕ) :
    (i.val+1)*B ≤ H.score z B D L x + u := by
  have hb := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
  by_cases hu : (i.val+1)*B ≤ u
  · omega
  have he : (i.val+1)*B-u ∈ H.scores z B D L x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨i,u,by omega,hx⟩⟩
  have hv : (i.val+1)*B-u ≤ H.score z B D L x := le_max' _ _ he
  omega

theorem score_step (z : H.Seed P) (B D L : ℕ) (h : H.Step x y a) :
    H.score z B D L y ≤ H.score z B D L x + 1 ∧
    H.score z B D L x ≤ H.score z B D L y + 1 := by
  constructor
  · rcases (H.score_ok z B D L y).2 with h₀|⟨i,u,he,hy⟩
    · omega
    have := H.charged (H.dim_prev h hy) B
    omega
  rcases (H.score_ok z B D L x).2 with h₀|⟨i,u,he,hx⟩
  · omega
  have := H.charged (H.dim_next h hx) B
  omega

def level (z : H.Seed P) (B D L : ℕ) (x : H.V) := (H.score z B D L x:ℝ)/B

theorem level_high (hb : 0 < B) : H.level z B D L x ≤ n := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < B)).mpr
  exact_mod_cast (H.score_ok z B D L x).1

theorem level_step (z : H.Seed P) (D L : ℕ) (h : H.Step x y a) (hb : 0 < B) :
    |H.level z B D L y - H.level z B D L x| ≤ 1/(B:ℝ) := by
  obtain ⟨h₁,h₂⟩ := H.score_step z B D L h
  have h₁' : (H.score z B D L y:ℝ) ≤ H.score z B D L x + (1:ℝ) := by exact_mod_cast h₁
  have h₂' : (H.score z B D L x:ℝ) ≤ H.score z B D L y + (1:ℝ) := by exact_mod_cast h₂
  rw [level,level,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < B)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

end Katznelson.FiniteRotation.Rows
end

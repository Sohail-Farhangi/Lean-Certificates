module
public import Katznelson.Phase

/-! Choose a level by simultaneously bounding all preceding addresses. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


open Classical
variable {n B : ℕ} {X : Type} (A : Fin n → X → ℕ → Prop) {x y : X}

def dark (x : X) (i : Fin n) (u : ℕ) := ∀ j : Fin n, j.val ≤ i.val → A j x u

def Near (x y : X) := ∀ i u, (A i x u → A i y (u+1)) ∧ (A i y u → A i x (u+1))

def film_Scored (B : ℕ) (x : X) (v : ℕ) :=
  v = 0 ∨ ∃ (i : Fin n) (u : ℕ), v+u = (i.val+1)*B ∧ dark A x i u

def film_scores (B : ℕ) (x : X) :=
  (Finset.range (n*B+1)).filter (film_Scored A B x)

theorem film_scored (B : ℕ) (x : X) :
    (film_scores A B x).Nonempty :=
  ⟨0,mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),Or.inl rfl⟩⟩

def film_score (B : ℕ) (x : X) :=
  (film_scores A B x).max' (film_scored A B x)

theorem film_score_ok (B : ℕ) (x : X) :
    film_score A B x ≤ n*B ∧ film_Scored A B x (film_score A B x) := by
  obtain ⟨hr,hs⟩ := mem_filter.mp (max'_mem _ (film_scored A B x))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp hr),hs⟩

theorem film_charged {i : Fin n} {u : ℕ} (hx : dark A x i u) (B : ℕ) :
    (i.val+1)*B ≤ film_score A B x + u := by
  have hb := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
  by_cases hu : (i.val+1)*B ≤ u
  · omega
  have he : (i.val+1)*B-u ∈ film_scores A B x :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),Or.inr ⟨i,u,by omega,hx⟩⟩
  have hv : (i.val+1)*B-u ≤ film_score A B x := le_max' _ _ he
  omega

theorem film_score_step (B : ℕ) (h : Near A x y) :
    film_score A B y ≤ film_score A B x + 1 ∧
    film_score A B x ≤ film_score A B y + 1 := by
  constructor
  · rcases (film_score_ok A B y).2 with h₀|⟨i,u,he,hy⟩
    · omega
    have := film_charged A (i := i) (u := u+1) (x := x) (fun j hj => (h j u).2 (hy j hj)) B
    omega
  rcases (film_score_ok A B x).2 with h₀|⟨i,u,he,hx⟩
  · omega
  have := film_charged A (i := i) (u := u+1) (x := y) (fun j hj => (h j u).1 (hx j hj)) B
  omega

def film_level (B : ℕ) (x : X) := (film_score A B x:ℝ)/B

theorem film_level_high (hb : 0 < B) : film_level A B x ≤ n := by
  apply (div_le_iff₀ (by positivity : (0:ℝ) < B)).mpr
  exact_mod_cast (film_score_ok A B x).1

theorem film_level_step (h : Near A x y) (hb : 0 < B) :
    |film_level A B y - film_level A B x| ≤ 1/(B:ℝ) := by
  obtain ⟨h₁,h₂⟩ := film_score_step A B h
  have h₁' : (film_score A B y:ℝ) ≤ film_score A B x + (1:ℝ) := by exact_mod_cast h₁
  have h₂' : (film_score A B x:ℝ) ≤ film_score A B y + (1:ℝ) := by exact_mod_cast h₂
  rw [film_level,film_level,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < B)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [abs_le]
  constructor <;> linarith

theorem film_earlier (hb : 0 < B) {j : Fin n} (hx : j.val < film_level A B x) :
    ∃ u ≤ n*B, A j x u := by
  have ht : j.val*B < film_score A B x := by
    exact_mod_cast (lt_div_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  rcases (film_score_ok A B x).2 with h₀|⟨i,u,he,hu⟩
  · omega
  have h₁ : j.val ≤ i.val := by
    by_contra! ha
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ j.val from ha)
    omega
  have h₂ : u ≤ n*B := by
    have := Nat.mul_le_mul_right B (show i.val+1 ≤ n from i.isLt)
    omega
  exact ⟨u,h₂,hu j h₁⟩

theorem film_lower (hb : 0 < B) {i : Fin n} (hx : film_level A B x < (i.val:ℝ)+1) :
    ∃ j : Fin n, j.val ≤ i.val ∧ ¬ A j x 0 := by
  by_contra! he
  have ht : film_score A B x < (i.val+1)*B := by
    exact_mod_cast (div_lt_iff₀ (by positivity : (0:ℝ) < B)).mp hx
  have := film_charged A (i := i) (x := x) (u := 0) he B
  omega

end Katznelson.DualGraph
end

module
public import Katznelson.PixelGrid
public import Katznelson.Region
public import Katznelson.Visits

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Table
open Finset Classical

variable {n M N J U : ℕ}

abbrev Photo (n M : ℕ) :=
  (Fin n → Fin (M*(M^2))) × (Fin n → Fin (M*1))

def view (u : Photo n M) : Row n :=
  (fun j => read (u.1 j),fun j => read (u.2 j))

theorem take (hm : 0 < M) (v : Row n) :
    ∃ u : Photo n M, near (M^2) v (view u) (1/(M:ℝ)) := by
  choose x hx using fun j => snapshot hm (show 0 < M^2 by positivity) (v.1 j)
  choose y hy using fun j => snapshot hm one_pos (v.2 j)
  exact ⟨(x,y),fun j => ⟨hx j,hy j⟩⟩

abbrev Instruction (n M : ℕ) := Off n 1 × Fin M × Photo n M

def play (s : Rates n) (x : V n M) (a : Instruction n M) : V n M :=
  fun l => if a.2.1 = l then view a.2.2 else change s (decode a.1) (x l)

def run (s : Rates n) (x : Fin M → Photo n M) (a : Fin N → Instruction n M) :
    ℕ → V n M
  | 0 => fun l => view (x l)
  | t+1 => if h : t < N then play s (run s x a t) (a ⟨t,h⟩) else fun l => view (x l)

def err (M t : ℕ) : ℝ := 1/M + t/(M:ℝ)^4

theorem err_low (M t : ℕ) : 1 / (M:ℝ) ≤ err M t :=
  le_add_of_nonneg_right (by positivity)

theorem err_high (hm : 0 < M) {t : ℕ} (ht : t ≤ M) : err M t ≤ 2 / (M:ℝ) := by
  have hu : (1:ℝ) ≤ M := by exact_mod_cast hm
  rw [err,show (2:ℝ)/M = 1/M + 1/M by ring,add_le_add_iff_left]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ht : (t:ℝ) ≤ M)
    (by positivity)).trans (by rw [← sq];exact pow_le_pow_right₀ hu (by decide))

theorem err_next (M t) : err M (t+1) = 1/(M:ℝ)^4 + err M t := by
  unfold err; push_cast; ring

def free (a : Fin N → Instruction n M) : Finset (Fin M) :=
  univ \ (univ.image fun b => (a b).2.1)

theorem untouched (a : Fin N → Instruction n M) : M ≤ (free a).card + N := by
  let f (b : Fin N) := (a b).2.1
  have hh := card_image_le (s := univ) (f := f)
  rw [card_univ,Fintype.card_fin] at hh
  change M ≤ (univ \ univ.image f).card + N
  rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  omega

end Katznelson.FiniteRotation.Table
end

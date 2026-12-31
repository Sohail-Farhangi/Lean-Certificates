module

public import PMix.Hits

/-! # Moving a compact annulus to the tested band -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter
open scoped Matrix
namespace PMix.Window

variable {k : ℕ} {ι : Type*} {A : ι → Square k} {h : Row k} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

def scale (H : ℕ → Row k) (t : ℝ) (b : ℕ) := |t| * total (H b)

theorem Regular.scale_growth (r : Regular D δ h ω) (t : ℝ) (b n : ℕ) :
    2^n * scale (height A h ω) t b ≤ scale (height A h ω) t (b+n) := by
  unfold scale
  rw [height_add,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg t)
  simpa only [seg_len] using height_growth r.rich (r.at_height b) (segment ω b n)

theorem Regular.band_exists (r : Regular D δ h ω) {t : ℝ} {i j : ℕ}
    (hl : scale (height A h ω) t i < 1/(2*D.B))
    (hu : 1/(2*D.B) ≤ scale (height A h ω) t j) (hij : i ≤ j) :
    ∃ l, i ≤ l ∧ l ≤ j ∧ t ∈ band D.B (height A h ω l) := by
  classical
  let H := height A h ω
  have hx : ∃ l, i ≤ l ∧ 1/(2*D.B) ≤ scale H t l := ⟨j,hij,hu⟩
  let l := Nat.find hx
  obtain ⟨hi,he⟩ := Nat.find_spec hx
  have hj : l ≤ j := Nat.find_min' hx ⟨hij,hu⟩
  have hlt : i < l := lt_of_le_of_ne hi (fun eq ↦ hl.not_ge (eq.symm ▸ he))
  have he' : scale H t (l-1) < 1/(2*D.B) := lt_of_not_ge (fun hn ↦
    Nat.find_min hx (show l-1 < l by omega) ⟨by omega,hn⟩)
  have hs : H l = H (l-1) ᵥ* A (ω (l-1)) := by
    have hh := height_add A h ω (l-1) 1
    simpa [show l-1+1 = l by omega,H,segment,word,multiply] using hh
  refine ⟨l,hi,hj,?_⟩
  change 1/(2*D.B) ≤ |t| * total (H l) at he
  change t ∈ band D.B (H l)
  rw [hs] at he ⊢
  exact (r.at_height _).cross_band (D.stretch _) he' he

theorem Regular.transfer (r : Regular D δ h ω) (a b : ℝ) (ha : 0 < a) :
    ∃ d : ℕ, ∀ s ≥ d, ∀ t : ℝ, a ≤ scale (height A h ω) t s →
      scale (height A h ω) t s ≤ b →
      ∃ l, s ≤ l+d ∧ l ≤ s+d ∧ t ∈ band D.B (height A h ω l) := by
  let β := 1/(2*D.B)
  have hp := D.two
  have hb : 0 < β := by unfold β; positivity
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (max (b/β) (β/a)) (by norm_num : (1:ℝ) < 2)
  obtain ⟨hl,hr⟩ := max_lt_iff.mp hd
  refine ⟨d,?_⟩
  intro s hs t ht hu
  have h₁ : scale (height A h ω) t (s-d) < β := by
    have he := r.scale_growth t (s-d) d
    rw [Nat.sub_add_cancel hs] at he
    exact lt_of_mul_lt_mul_left ((he.trans hu).trans_lt ((div_lt_iff₀ hb).mp hl))
      (by positivity)
  have h₂ : β ≤ scale (height A h ω) t (s+d) :=
    (((div_lt_iff₀ ha).mp hr).le.trans (mul_le_mul_of_nonneg_left ht (by positivity))).trans
      (r.scale_growth t s d)
  obtain ⟨l,hi,hj,he⟩ := r.band_exists h₁ h₂ (by omega)
  exact ⟨l,by omega,hj,he⟩

end PMix.Window

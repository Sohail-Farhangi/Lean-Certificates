module

public import PMix.NameClock

/-! # Local reconstruction of a past symbol along regular backward orbits -/
@[expose] public section
noncomputable section
open PMix.Rauzy Set Filter
open scoped Topology
namespace PMix.Cuts.Clock

variable {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ} {h : Fin d → ℕ}
    {T f : ℝ → ℝ} (C : Clock p x h T f) {t : ℝ}

def Inside (p : Rows (Fin d)) (x : Fin d → ℝ) (h : Fin d → ℕ)
    (T : ℝ → ℝ) (y : ℝ) :=
  ∃ i, ∃ u ∈ piece p.top x i, ∃ a < h i, T^[a] u = y

include C in
theorem backward (k : ℕ) (hk : 0 < k) (ht : t ∈ base x) (h₀ : 0 < t)
    (hr : Behind p x t) : ∃ b : ℝ, ∀ᶠ r in 𝓝 (0:ℝ),
      ∃ y : ℝ, Inside p x h T y ∧ T^[k] y = t+r ∧ f y = b := by
  induction k using Nat.strong_induction_on generalizing t with
  | h k ih =>
    obtain ⟨i,u,hu,rfl,hu',hu₀,hur⟩ := pre_regular C.valid C.width ht h₀ hr
    have h₁ : u ∈ piece p.top x i := Ioo_subset_Ico_self hu
    have h₂ : ∀ᶠ r in 𝓝 (0:ℝ), u+r ∈ piece p.top x i := by
      have he : Tendsto (fun r : ℝ ↦ u+r) (𝓝 0) (𝓝 u) := by
        simpa using (show Tendsto id (𝓝 (0:ℝ)) (𝓝 0) from tendsto_id).const_add u
      exact he.eventually (Ico_mem_nhds hu.1 hu.2)
    rcases le_or_gt k (h i) with hl|hl
    · refine ⟨f (T^[h i-k] u),?_⟩
      filter_upwards [h₂] with r hr'
      have he : h i - k < h i := Nat.sub_lt (C.pos _) hk
      refine ⟨_,⟨i,u+r,hr',h i-k,he,rfl⟩,?_,C.letter _ _ hr' _ h₁ _ he⟩
      rw [← Function.iterate_add_apply,Nat.add_sub_of_le hl,C.arrival _ _ hr',
        C.translation h₁ hr']
    obtain ⟨b,hb⟩ := ih (k-h i) (Nat.sub_lt hk (C.pos _)) (by omega) hu' hu₀ hur
    refine ⟨b,?_⟩
    filter_upwards [h₂,hb] with r hr' hy
    obtain ⟨y,hy,he,hb'⟩ := hy
    refine ⟨y,hy,?_,hb'⟩
    rw [← Nat.add_sub_of_le hl.le,Function.iterate_add_apply,he,
      C.arrival _ _ hr', C.translation h₁ hr']

end PMix.Cuts.Clock

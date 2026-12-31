module

public import PMix.DelayCut

/-! # Exponential rarity of simultaneous affine-line tests under sparse interruptions -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Filter Real
namespace PMix.Window

variable {k : ℕ} {ι : Type*} [Fintype ι] {P : Dictionary ι} {A : ι → Square k}
    {δ κ K : ℝ}

/-- Two allowed starts: a bounded family with a lattice gap, or a
primitive height with an exponentially shrinking cutoff on each side. -/
def Input (K κ a : ℝ) (n : ℕ) (h : Row k) (S : Set ℝ) :=
  ((∀ t ∈ S, ‖t • h‖ ≤ K) ∧ Apart h S κ) ∨
  (Primitive h ∧ 1 ≤ total h ∧ total h ≤ K ∧ S = Set.Icc (exp (-a*n)) (1-exp (-a*n)))

def FreeEstimate (P : Dictionary ι) (A : ι → Square k) (δ : ℝ) :=
  ∀ K κ : ℝ, 0 < κ → ∃ a γ η : ℝ, 0 < a ∧ a < 1/2 ∧ 0 < γ ∧ 0 < η ∧
    ∀ᶠ n : ℕ in atTop, ∀ (f : ℕ → Prop) (b : ℕ), ((imposed f b n).card:ℝ) ≤ a*n →
      ∀ (h : Row k) (S : Set ℝ), Direction δ h → Input K κ a n h S →
        (P.trials f).ev b n (fun w ↦ flagOf (failure A a η h S n w)) ≤ exp (-γ*n)

theorem free_estimate (ha : Rich A δ) (hg : ∀ i, LatticeAction (A i))
    (P : Dictionary ι) : FreeEstimate P A δ := by
  intro K κ hk
  have ht : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := ha.dim; omega)
  obtain ⟨Q,hK,hh⟩ := choose_frame ha hg P (max (K+1) (2*k/κ)) (κ/2/k) (by positivity)
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hK
  obtain ⟨c,γ,hc,hc',hγ,hp⟩ := Q.rare
  obtain ⟨a,hap,hac,hd⟩ := delay_cut hc
  refine ⟨a,γ,Q.η,hap,hac.trans_lt hc',hγ,Q.radius,?_⟩
  filter_upwards [hp,hd] with n hn hn'
  intro f b hf h S hh' hs
  obtain ⟨r,hr,he⟩ := hn'
  have hseed : ∃ d : ℕ, Q.Seed h S d ∧ (d:ℝ) ≤ c*n := by
    rcases hs with ⟨hb,hs⟩|⟨hu,hp',hb,rfl⟩
    · refine ⟨0,Q.annulus hk hh' (fun t hts ↦ ?_) hs ?_ ((div_le_iff₀ hk).mp h₂),
        by simp; positivity⟩
      · linarith only [h₁,hb t hts]
      · rw [mul_comm]; exact (le_div_iff₀ ht).mp hh
    · exact ⟨r,Q.primitive hh' hu hp' (by linarith) (exp_pos _).le he,hr⟩
  obtain ⟨d,hsd,hd'⟩ := hseed
  have hle := mul_le_mul_of_nonneg_right hac (Nat.cast_nonneg n)
  refine le_trans ?_ (hn hsd hd' f b (hf.trans hle))
  apply Trials.mono
  intro w _
  unfold flagOf
  split
  · rename_i hw
    obtain ⟨t,ht',hwt⟩ := hw
    rw [ite_eq_left (show failure A c Q.η h S n w from ⟨t,ht',hwt.trans hle⟩)]
  · split <;> norm_num

end PMix.Window

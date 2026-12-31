module

public import PCoeff.MixedChecked

/-! # Uniform sparse rejections for root and moving phases -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Mixed

open PMix.Tree PMix.Wedge Matrix
open scoped Matrix
variable {k : ℕ} {ι η : Type*} [Fintype ι] [Fintype η] {P : Trials ι} {A : ι → Square k} {δ : ℝ}

variable (D : Dictionary ι) (g : ι → η) (S : ℕ → Option η) {M : η → Square k} {h : Row k}


open Real

def check (T : Settings M) (h : Row k) (u : List η) (n : ℕ) (w : List η) :=
  failure M T.a T.η h (initialBand T.a n) n w ∨
  failure M T.a T.η (h ᵥ* multiply M u) (band T.B (h ᵥ* multiply M u)) n w

theorem stretch_more {B C : ℝ} {N : Square k} (h : Stretch B N) (hs : B ≤ C) :
    Stretch C N := by
  exact ⟨h.one.trans hs,fun x ↦ (h.upper _).trans
      (mul_le_mul_of_nonneg_right hs (norm_nonneg _)),
    fun x ↦ (h.lower _).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _)),
    fun x hx ↦ (h.grows _ hx).trans (mul_le_mul_of_nonneg_right hs
      (Finset.sum_nonneg (fun i _ ↦ hx i)))⟩

theorem screen (K : ℝ) (q : Ready (image D.iid (fun _ ↦ g)) M h δ) :
    ∃ T : Settings M, K ≤ T.B ∧ ∀ S : ℕ → Option η, RareTest D (checked g S T.a (check T h)) := by
  have hk := q.rich.dim
  have : NeZero k := ⟨by omega⟩
  obtain ⟨B₀,hB₀,hb₀⟩ := stretch_exists q.rich.adm
  let B := max B₀ K
  have hB : 2 ≤ B := hB₀.trans (le_max_left _ _)
  have hb (i) : Stretch B (M i) := stretch_more (hb₀ i) (le_max_left _ _)
  let κ := min (δ * (1/(2*B))) (1/2)
  have hκ : 0 < κ := by
    have hd := q.rich.pos
    have hb' : 0 < B := by linarith
    unfold κ
    positivity
  obtain ⟨a,γ,η₀,ha,ha',hγ,hη,he⟩ := q.estimate (total h) κ hκ
  refine ⟨⟨B,a,η₀,γ,hB,ha,ha',hη,hγ,hb⟩,le_max_right _ _,fun s ↦ ?_⟩
  have hi : RareTest D (checked g s a
      (fun _ n w ↦ failure M a η₀ h (initialBand a n) n w)) := by
    apply checked_rare D g s _ hγ
    filter_upwards [he] with n hn u hu
    exact hn (run D g s) u.length hu h _ q.dir (.inr ⟨q.primitive,q.ge,le_rfl,rfl⟩)

  have hj : RareTest D (checked g s a
      (fun u n w ↦ failure M a η₀ (h ᵥ* multiply M u) (band B (h ᵥ* multiply M u)) n w)) := by
    apply checked_rare D g s _ hγ
    filter_upwards [he] with n hn u hu
    have hv := q.dir.image (Admissible.words q.rich.adm (recode (fill g s) 0 u))
    exact hn (run D g s) u.length hu _ _ hv (.inl ⟨fun _ hs ↦ (hv.band_upper hs).trans
      (le_trans (by norm_num) q.ge),hv.band_apart q.rich.pos B⟩)
  apply (hi.union hj).weaken
  rintro u n w ⟨ha,h₁|h₂⟩
  · exact .inl ⟨ha,h₁⟩
  exact .inr ⟨ha,h₂⟩

end PMix.Window.Mixed

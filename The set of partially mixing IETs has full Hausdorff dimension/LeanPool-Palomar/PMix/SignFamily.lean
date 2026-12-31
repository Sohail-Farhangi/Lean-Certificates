module

public import PMix.SignBlock
public import PMix.GridBox

/-! # Exponential exclusion of integer relations, simultaneously up to exponential height -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Tree Matrix Filter Finset Real
open scoped Matrix Classical
namespace PMix.Window

variable {k : ℕ} {δ : ℝ} {ι : Type*} [Fintype ι] {A : ι → Square k}
    {P : Dictionary ι} {h : Row k}

def cutoff (c : ℝ) (n : ℕ) := (exp (c*n) - 1) / 2

def signFailure (A : ι → Square k) (c : ℝ) (n : ℕ) (w : List ι) :=
  ∃ v : Row k, Grid v ∧ v ≠ 0 ∧ ‖v‖ ≤ cutoff c n ∧ ¬ Signed (multiply A w *ᵥ v)

theorem cutoff_top {c : ℝ} (hc : 0 < c) :
    Tendsto (cutoff c) atTop atTop := by
  have ht : Tendsto (fun n : ℕ ↦ exp (c*n)) atTop atTop := Real.tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  refine tendsto_atTop.2 fun a ↦ ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (2*a+1))] with n hn
  unfold cutoff
  linarith

theorem Qualified.sign_family (q : Qualified P A h δ) :
    ∃ c γ : ℝ, 0 < c ∧ 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ j : ℕ,
      P.iid.ev j n (fun w ↦ flagOf (signFailure A c n w)) ≤ exp (-γ*n) := by
  obtain ⟨r,hr,hr'⟩ := q.rare_sign
  have hk : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by have := q.rich.dim; omega)
  let c := r / (2*k)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,r/2,hc,by positivity,?_⟩
  filter_upwards [hr',(cutoff_top hc).eventually (eventually_ge_atTop 0)] with n hn hn'
  intro j
  let B := (gridBox (0 : Row k) (cutoff c n)).erase 0
  calc
    _ ≤ P.iid.ev j n (fun w ↦ ∑ v ∈ B, mixed A v w) := by
      apply Trials.mono
      intro w _
      have hnn (v : Row k) (_ : v ∈ B) : 0 ≤ mixed A v w := by
        unfold mixed flagOf; split <;> norm_num
      unfold flagOf
      split
      · rename_i hf
        obtain ⟨v,hg,hv,hu,hs⟩ := hf
        have hv' : v ∈ B := mem_erase.mpr ⟨hv,mem_gridBox
          (hg.sub (grid_zero k)) (by rwa [sub_zero])⟩
        exact le_trans (by simp [mixed,flagOf,hs]) (single_le_sum hnn hv')
      · exact sum_nonneg hnn
    _ = ∑ v ∈ B, P.iid.ev j n (mixed A v) := Trials.ev_sum ..
    _ ≤ ∑ _v ∈ B, exp (-r*n) := sum_le_sum fun v hv ↦ hn j v (mem_erase.mp hv).1
    _ ≤ (2 * cutoff c n + 1)^k * exp (-r*n) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right
        ((Nat.cast_le.mpr (card_le_card (erase_subset _ _))).trans (gridBox_card 0 hn'))
        (exp_pos _).le
    _ = exp (-(r/2)*n) := by
      rw [show 2 * cutoff c n + 1 = exp (c*n) by unfold cutoff; ring,
        ← exp_nat_mul,← exp_add]
      congr 1
      unfold c
      field_simp
      ring

end PMix.Window

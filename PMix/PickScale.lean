module

public import PMix.Depth

/-! # Choosing a terminal stage from a prescribed comparison time -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Tree Matrix Filter
open scoped Classical Matrix
namespace PMix.Reversal
variable {k : ℕ} {ι : Type*} {A : ι → Square (k+2)} {h : Row (k+2)} {δ : ℝ}
    {ω : ℕ → ι} {D : Settings A}

theorem scale_up (r : Regular D δ h ω) (p m : ℕ) :
    total (height A h ω (p+m)) ≤ D.B^m * total (height A h ω p) := by
  rw [height_add]
  have hv := (Stretch.words r.rich.adm D.stretch (Window.segment ω p m)).grows _
    (r.at_height p).nonneg
  rwa [seg_len] at hv

theorem pick_scale (r : Regular D δ h ω) (p : ℕ) {q : ℝ}
    (hq : 2 * total (height A h ω p) ≤ q) :
    ∃ N ≥ p, 2 * total (height A h ω N) ≤ q ∧ q ≤ (2*D.B)*total (height A h ω N) := by
  have hh : ∃ N ≥ p, q < 2 * total (height A h ω N) :=
    ((eventually_ge_atTop p).and (((scales_top r).const_mul_atTop
      (by norm_num : (0:ℝ)<2)).eventually (eventually_gt_atTop q))).exists
  let m := Nat.find hh
  obtain ⟨hm,hm'⟩ := show p ≤ m ∧ q < 2 * total (height A h ω m) from Nat.find_spec hh
  have hp : p < m := lt_of_le_of_ne hm fun he ↦ hm'.not_ge (he ▸ hq)

  refine ⟨m-1,by omega,le_of_not_gt (fun hh' ↦
    Nat.find_min hh (show m-1 < m by omega) ⟨by omega,hh'⟩),?_⟩
  have he := scale_up r (m-1) 1
  rw [show m-1+1=m by omega,pow_one] at he
  linarith only [hm',he]

end PMix.Reversal

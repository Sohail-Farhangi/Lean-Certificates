module

public import PMix.SuspensionStrip

/-! # Translations on unfolded suspension coordinates -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
open Set
variable {A : Type*} (R : RoofMap A)

abbrev Phase := ↥R.strip

def project (p : A × ℝ) : R.Phase := ⟨_,R.exp_spec p⟩

theorem project_val (p : R.Phase) : R.project p.val = p := by
  ext1
  simp only [project,R.exp_zero p.property,zpow_zero]
  rfl

theorem project_shift (p : A × ℝ) (b : ℤ) : R.project ((R.deck ^ b) p) = R.project p := by
  apply Subtype.ext
  simp only [project,R.exp_shift,← R.deck_add,sub_add_cancel]

def translate (s : ℝ) (p : A × ℝ) := (p.1,p.2+s)

theorem commute (s : ℝ) :
    Function.Commute R.deck (translate s : A × ℝ → A × ℝ) := by
  intro p
  exact Prod.ext rfl (by change p.2 + s - R.roof p.1 = p.2 - R.roof p.1 + s; ring)

theorem intSteps {P : ℤ → Prop} (i : ℤ) (zero : P 0)
    (succ : ∀ j, P j → P (j+1)) (pred : ∀ j, P j → P (j-1)) : P i := by
  cases i with
  | ofNat n =>
    induction n with
    | zero => exact zero
    | succ n ih => exact succ _ ih
  | negSucc n =>
    induction n with
    | zero => exact pred _ zero
    | succ n ih => exact pred _ ih

theorem shift_commute (s : ℝ) (b : ℤ) (p : A × ℝ) :
    translate s ((R.deck ^ b) p) = (R.deck ^ b) (translate s p) := by
  induction b using intSteps with
  | zero => simp
  | succ n ih =>
    rw [R.deck_succ,R.deck_succ,← R.commute s,ih]
  | pred n ih =>
    rw [R.deck_sub,R.deck_sub]
    apply R.deck.injective
    rw [R.commute s,Equiv.apply_symm_apply,Equiv.apply_symm_apply,ih]

def advance (s : ℝ) (p : R.Phase) := R.project (translate s p.val)

theorem advance_project (s : ℝ) (p : A × ℝ) :
    R.advance s (R.project p) = R.project (translate s p) := by
  rw [advance]
  change R.project (translate s ((R.deck ^ R.exponent p) p)) = _
  rw [R.shift_commute,R.project_shift]

theorem advance_zero (p : R.Phase) : R.advance 0 p = p := by
  simpa [advance,translate] using R.project_val p

theorem advance_add (s t : ℝ) (p : R.Phase) :
    R.advance (s+t) p = R.advance t (R.advance s p) := by
  change R.project (translate (s+t) p.val) = R.advance t (R.project (translate s p.val))
  rw [R.advance_project]
  simp only [translate,add_assoc]

def move (s : ℝ) : Equiv.Perm R.Phase where
  toFun := R.advance s
  invFun := R.advance (-s)
  left_inv x := by rw [← R.advance_add,add_neg_cancel,R.advance_zero]
  right_inv x := by rw [← R.advance_add,neg_add_cancel,R.advance_zero]

def motion : Sectors.Motion R.Phase := ⟨R.move,R.advance_zero,R.advance_add⟩

end PMix.RoofMap

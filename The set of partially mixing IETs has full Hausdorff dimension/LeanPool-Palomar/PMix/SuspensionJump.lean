module

public import PMix.SuspensionEquiv

/-! # Countable displacement under powers of the deck map -/
@[expose] public section
noncomputable section
namespace PMix.RoofMap
variable {K : Subfield ℝ} {X A : Type*}

theorem displacement {E : Equiv.Perm X} {f : X → ℝ}
    (h : ∀ p, f (E p) - f p ∈ K) (p : X) (i : ℤ) : f ((E ^ i) p) - f p ∈ K := by
  induction i using intSteps with
  | zero => simp
  | succ j ih =>
    rw [add_comm,zpow_add,zpow_one]
    simpa only [Equiv.Perm.mul_apply, sub_add_sub_cancel] using K.add_mem (h ((E^j) p)) ih
  | pred j ih =>
    have he : E ((E^(j-1)) p) = (E^j) p := by
      rw [← show (E ^ (1:ℤ)) * (E^(j-1)) = E^j by rw [← zpow_add,add_sub_cancel],
        zpow_one]
      rfl
    have hh := h ((E^(j-1)) p)
    rw [he] at hh
    rw [show f ((E^(j-1)) p) - f p =
      (f ((E^j) p) - f p) - (f ((E^j) p) - f ((E^(j-1)) p)) by ring]
    exact K.sub_mem ih hh

variable {R : RoofMap A}

theorem time_jump (hr : ∀ p, R.roof p ∈ K) (s : ℝ) (p : R.Phase) :
    (R.move s p).val.2 - (p.val.2 + s) ∈ K := by
  have h (x : A × ℝ) : (R.deck x).2 - x.2 ∈ K := by
    change (x.2 - R.roof x.1) - x.2 ∈ K
    simpa using K.neg_mem (hr x.1)
  exact displacement (E := R.deck) (f := Prod.snd) h (translate s p.val)
    (R.exponent (translate s p.val))

theorem base_jump {f : A → ℝ} (hb : ∀ p, f (R.base p) - f p ∈ K) (s : ℝ) (p : R.Phase) :
    f (R.move s p).val.1 - f p.val.1 ∈ K :=
  displacement (E := R.deck) (f := fun x ↦ f x.1) (fun x ↦ hb x.1) (translate s p.val)
    (R.exponent (translate s p.val))

end PMix.RoofMap

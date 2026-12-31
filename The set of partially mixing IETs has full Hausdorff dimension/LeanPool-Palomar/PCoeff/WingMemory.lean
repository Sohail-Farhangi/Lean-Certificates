module

public import PCoeff.WingRestrict
public import PCoeff.ClaspForget

/-! # Forgetting along every segment of a joined history -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}


theorem memory (h : W.Joined Y) (hb : 1 ≤ B) :
    ∃ r : ℕ, 0 < r ∧ ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ) (x y : Row S.base.dim),
      (∀ i, 0 ≤ x i) → 0 < total x → (∀ i, 0 ≤ y i) → 0 < total y →
        B^m * dist (hat (x ᵥ* prod Y s (r*m))) (hat (y ᵥ* prod Y s (r*m))) ≤ 1 := by
  let _ := (W.finite_range h).fintype
  have : Nonempty (Set.range Y) := ⟨letter Y 0⟩
  obtain ⟨_,ha⟩ := restrict_growth Y
  obtain ⟨_,hr⟩ := Clasp.reset_exists ha (fun i ↦
    S.base.bundle_ge S.cut S.standard.1 S.lit S.four id i.val)
  obtain ⟨r,hp,hh⟩ := Clasp.forget hr hb
  refine ⟨r,hp,?_⟩
  filter_upwards [hh] with m hm s x y
  rw [restrict_eq]
  exact hm _ (length_word _ _) x y

end Wings

end Thread

end PMix.Fixed

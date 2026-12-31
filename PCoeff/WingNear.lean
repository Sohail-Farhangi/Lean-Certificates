module

public import PCoeff.WingForce
public import PCoeff.WingAdjust
public import PCoeff.WingEnlarge

/-! # Positive frequency near the central word after a short displacement -/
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

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


theorem nearby (h : W.Joined Y) (hf : Junction Y) (hb : 2 ≤ B) (p : ℕ) :
    ∃ (P : ℕ) (η : ℝ), 0 < η ∧
      ∀ᶠ m : ℕ in atTop, ∀ (s : ℤ) (H : ℕ → Row S.base.dim) (b j d : ℕ),
        P*m ≤ j → j+P*m ≤ d → Trail Y s H b d →
        1 ≤ s+j+((p*m:ℕ):ℤ) → s+j ≤ 1+((p*m:ℕ):ℤ) →
        ∀ t ∈ band B (H (b+j)), (m:ℝ) < ((hits H η t (b+j) (P*m)).card:ℝ) := by
  obtain ⟨V,hv,hs⟩ := W.bounded h
  obtain ⟨r,a,η,_,ha,he,hj⟩ := hf
  obtain ⟨D,hD,hl,hh⟩ := enlarge p ha (one_le_two.trans hv) B
  let P := p+r*D+D
  have htop : Tendsto (fun m : ℕ ↦ D*m) atTop atTop :=
    tendsto_atTop_mono (fun i ↦ Nat.le_mul_of_pos_left i hD) tendsto_id
  refine ⟨P,η,he,?_⟩
  filter_upwards [hh,htop.eventually hj] with m hm hJ
  intro s H b j d hj hd ht h₁ h₂ t hu
  have hP : P*m = p*m+r*(D*m)+D*m := by unfold P; ring
  let e := (1-s).toNat
  have hshift : s + (e:ℤ) = 1 := by unfold e; omega
  have hw := ht.adjust (one_le_two.trans hv) hs (j := j) (e := e) (l := p*m)
    (by omega) (by omega) (by omega) (by omega) hb hm hu
  have h₃ := hJ H (b+e-r*(D*m)) (ht.sub (by omega) (by omega) (by omega))
  rw [show b+e-r*(D*m)+r*(D*m) = b+e by omega] at h₃
  have h₄ := h₃ t hw.1 hw.2
  have h₅ : ((hits H η t (b+e) (D*m)).card:ℝ) ≤
      (hits H η t (b+j) (P*m)).card + ((p*m:ℕ):ℝ) := by
    exact_mod_cast Gate.hits_move H η t (u := b+e) (l := D*m) (b := b+j)
      (n := P*m) (d := p*m) (by omega) (by omega)
  push_cast at h₄ h₅
  linarith only [h₄,h₅,mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg m : (0:ℝ) ≤ m)]

end Wings

end Thread

end PMix.Fixed

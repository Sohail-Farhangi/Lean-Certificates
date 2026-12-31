module

public import PCoeff.LoftCorrect
public import PCoeff.LoftCredit

/-! # A corrected account at two classes of prefix -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed





namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}


namespace Loft
variable {α β : ℝ} {M N : ℕ}


variable {G : Set ℝ} {w : Fin k}

theorem account (hp : Standard p) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < height p z i)
    (hd : 0 < d) (hsub : G ⊆ base x)
    (hA : ∀ a ∈ G, ∃ i, a-d < position p.top x i ∧ position p.top x i ≤ a)
    (ht : Two p w) (hG : Gap p x d w) (ho : Run p x v o d e)
    (hv : height p (v-f) = 0)
    {g : ℝ → Fin k → ℝ} {n : ℝ → ℕ}
    (hw : ∀ a ∈ G, Run p x (g a) (n a) d a ∧ height p (g a-f) = 0) :
    Account G (p.iet x)
      (fun a ↦ delta (p.iet x) (n a) o a e a - credit p x a d (n a) w) e d := by
  intro a ha m hb
  obtain ⟨h₁,h₂⟩ := hw a ha
  obtain ⟨h₃,h₄⟩ := hw _ hb
  obtain ⟨i,h₅,h₆⟩ := hA _ ha
  let b := (p.iet x)^[m+1] a
  have hv' : height p (g b-g a) = 0 := by
    rw [← sub_sub_sub_cancel_right (g b) (g a) f]
    change row p (g b-f-(g a-f)) = 0
    rw [map_sub,show row p (g b-f) = 0 from h₄,show row p (g a-f) = 0 from h₂,sub_zero]
  have hh := corrected hp hx hi hz (hsub ha) hd h₁ h₃ hv' h₅ h₆ (m:=m) rfl ht hG
  rw [levy_eq hp.1 hx (hsub ha) h₃ ho ((same_jump h₄).trans (same_jump hv).symm) rfl] at hh
  have hf : position p.top (g b - g a) w = position p.top (g b) w - position p.top (g a) w :=
    (readFlag p.top w).map_sub _ _
  dsimp only [credit]
  rw [h₁.left hp.1 hx,h₃.left hp.1 hx]
  unfold adjustment at hh
  dsimp only [b] at *
  linarith only [hh,hf]

end Loft
end Relay
end RankBand
end PMix.Fixed

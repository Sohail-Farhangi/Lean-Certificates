module

public import PCoeff.BridgeFee

/-! # Extracting the ordered parallel words from a transition of successful runs -/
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

open Prism.Hinge.Strand Matrix
variable {P W : List (Fin k)}


theorem bridge (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hi : PMix.Window.Independent x) (hz : ∀ i, 0 < Suspend.height p z i)
    (ha : a ∈ base x) (hd : 0 < d) (h₁ : Run p x f n d a) (h₂ : Run p x g l d b)
    (hv : Suspend.height p (g-f) = 0) (hm : (p.iet x)^[m+1] a = b) :
    ∃ U V : List (Fin k), follows p x U a b ∧ follows p x V (a-d) (b-d) ∧
      0 < U.length ∧ 0 < V.length ∧ vector V - vector U = g-f ∧
      skewSum p V - skewSum p U =
        2*levy (p.iet x) n l m a b d + adjustment (p.iet x) n l a b d + ((l:ℝ)-n) := by
  have ht := later hp hx hz ha h₁ h₂ (roof_eq hp hv z).symm hm
  obtain ⟨U,hu,hl,hb⟩ := orbit_word hp hx ha (m+1)
  rw [hm] at hu hb
  obtain ⟨P,hP,rfl,rfl⟩ := h₁
  obtain ⟨W,hW,rfl,rfl⟩ := h₂
  obtain ⟨V,he,hV⟩ := follow_prefix hp hx hP (follow_add hu hW)
    (by rw [List.length_append,hl]; exact ht.le)
  have hn := congrArg List.length he
  rw [List.length_append,List.length_append,hl] at hn
  exact ⟨U,V,hu,hV,by omega,by omega,bridge_vector he,
    skew_fee hp hx hd (orbit_inj hp hx hi hz ha) (orbit_inj hp hx hi hz hb) hP hW hu hl he hv⟩

end Loft
end Relay
end RankBand
end PMix.Fixed

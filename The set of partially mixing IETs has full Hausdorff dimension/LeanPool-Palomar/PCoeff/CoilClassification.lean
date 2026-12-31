module

public import PCoeff.CoilBefore
public import PCoeff.CoilMatch
public import PCoeff.OakFund

/-! # All solitary standard rows satisfy the successful-head budget -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {a b c d e : Fin k} {C D E F : List (Fin k)}


namespace Coil
variable {P Q X Y L R M N : List (Fin k)}

variable {n m : ℕ} {J K P₁ P₂ Q₁ Q₂ : List (Fin k)}

open PMix.Fixed.RankBand.Relay.Loft.Reflected
variable {v : Fin k → ℝ}

open PMix.Fixed.RankBand.Relay PMix.Window

open PMix.Fixed.RankBand RankBand.Relay.Loft PMix.Fixed.Absolute.Frame
variable {E : Arrow (Fin k)} {H I : Matrix (Fin k) (Fin k) ℝ}


theorem faithful_match (hp : p.Valid) (hf : Faithful p) (i : Fin k) : Matched p := by
  have he v (hv : Suspend.height p v = 0) : position p.top v = 0 := by
    rw [hf v hv,← pw_vec,zero_vecMul]
  refine ⟨i,fun v hv _ ↦ .inl (congrFun (he v hv) _),upper p,upper_split hp,?_⟩
  intro v _ hv hu
  rw [he v hv,Pi.zero_apply,abs_zero] at hu
  exact (zero_ne_one hu).elim

theorem matched_path (hp : p.Valid) (h : Walk p l q) (ht : Matched q) : Matched p := by
  induction h with
  | nil => exact ht
  | cons he _ ih => exact matched_before hp he (ih (he.valid hp) ht)

theorem classified (hp : Standard p) (hs : Solitary p) :
    p.bottom = p.top.reverse ∨ Matched p := by
  obtain ⟨hp,a,b,X,Y,hn,h₁,h₂⟩ := hp
  have ha : Axis p a b X Y := ⟨hp,hn,h₁,h₂⟩
  by_cases he : Y = X.reverse
  · left; simp [h₁,h₂,he]
  obtain ⟨q,⟨l,h⟩,hq⟩ := destination ha hs he
  right
  exact matched_path hp h (hq.elim (fun hf ↦ faithful_match (h.valid hp) hf a) id)

theorem funded (hk : 4 ≤ k) (hp : Standard p) (hs : Solitary p) : Funded p := by
  rcases classified hp hs with hr|hm
  · exact funded_reversal hk hr
  exact hm.funded

end Coil
end Hinge
end Prism
end PMix.Fixed

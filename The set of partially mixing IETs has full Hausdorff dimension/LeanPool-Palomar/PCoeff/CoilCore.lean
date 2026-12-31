module

public import PCoeff.CoilSpine
public import PCoeff.CoilTones

/-! # The core identity, also at the omitted letters -/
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


theorem Spine.flip_at (h : Spine p L) (hp : p.Valid) (hs : ∀ i, i ∉ L → v i = 0)
    (hi : i ∈ L) :
    position p.top v i + v i + position p.bottom v i = ∑ j, v j := by
  have hu := restrict_list h.top hp.1 (v:=v) (fun i _ ↦ hs i)
  have hd := restrict_list h.bot hp.2.1 (v:=v)
    (fun i _ hn ↦ hs i (by simpa using hn))
  rw [← hu.2 i hi,← hd.2 i (by simpa using hi),flip (hp.1.sublist h.top) hi,hu.1,
    spanLen_full hp.1 (fun i ↦ (hp.2.2 i).1)]

theorem Spine.step (h : Spine p L) (hp : p.Valid) (hv : height p v = 0) (hi : i ∈ L) :
    position p.top v i + v i + position p.top v i = ∑ j, v j := by
  have ht := h.flip_at hp (h.outside v hv) hi
  have he := congrFun hv i
  rw [height_eq,Suspend.up,dn,Pi.zero_apply] at he
  linarith only [he,ht]

theorem Spine.tones (h : Spine p L) (hp : p.Valid) (hv : height p v = 0) (i : Fin k) :
    position p.top v i = 0 ∨ position p.top v i = ∑ j, v j := by
  have ht := Coil.tones (t:=0) (s:=∑ j, v j) (v:=v) hp.1 (hp.2.2 i).1 (Or.inl rfl)
    (fun j _ hj ↦ by simpa only [zero_add] using h.step hp hv (show j ∈ L from Classical.byContradiction fun hj' ↦ hj (h.outside v hv j hj')))
  simpa only [zero_add] using ht

end Coil
end Hinge
end Prism
end PMix.Fixed

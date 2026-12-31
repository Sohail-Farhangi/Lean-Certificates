module

public import PCoeff.RowDepth

/-! # Transporting ranks up to and including the right boundary -/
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

namespace PrismPair
variable {L J : ℝ}

open scoped Classical
variable {P Q : Span} {D E R : Finset Span}

namespace Loom
variable {A B C F G : Finset ℝ} {q q' o o' : ℝ → ℝ} {ξ η : ℝ → List ℝ}
  {X Y Z H : List ℝ}

namespace RowArc


theorem closed_jump (hp : p.Valid) (hx : ∀ i, 0 < x i) (hf : Run p x f m d a)
    (ht : t ∈ Icc (position p.top x i) (position p.top x i + x i)) :
    rank (p.iet x) m (p.iet x a) (t+p.jump x i) =
      rank (p.iet x) m a t + p.jump f i := by
  obtain ⟨U,hu,rfl,rfl⟩ := hf
  obtain ⟨g,h,h',_⟩ := chart hp hx hu (i:=i) (u:=t-position p.top x i)
    ⟨sub_nonneg.mpr ht.1,sub_le_iff_le_add'.mpr ht.2⟩
  rw [show position p.top x i + (t-position p.top x i) = t by ring] at h
  rw [h,Rows.jump,Rows.jump,show t+(position p.bottom x i-position p.top x i) =
    position p.bottom x i + (t-position p.top x i) by ring,h']
  ring

end RowArc
end Loom

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed

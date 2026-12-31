module

public import PCoeff.OarDouble
public import PCoeff.OarComplement

/-! # Disappearance of reflected intersections at a branch boundary -/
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


variable {A B : Span}

theorem Ledger.no_cross (h : Ledger (p.iet x) L c P U.length V.length R)
    (hp : p.Valid) (hx : ∀ i, 0 < x i) (hr : p.bottom = p.top.reverse)
    (hl : L = ∑ i, x i) (hu : follows p x U P.hi Q.hi) (hv : follows p x V P.lo Q.lo)
    (hc : 2*c+((V.length:ℝ)-U.length)=1)
    (ha : P ∉ R) (hb : Q ∉ R)
    (hf : frame A L) (hA : A ∈ insert P R) (hB : B ∈ insert Q R)
    (he : t = position p.top x i ∨ t = position p.top x i + x i) :
    ¬ CrossesAt A B L t := by
  intro ht
  have ht₀ := hf.1.trans_lt ht.1.1
  have ht₁ := ht.1.2.trans_le hf.2
  have ha' := one_le hA ht.1
  have hb' := one_le hB ht.2
  rw [h.depart ⟨ht₀,ht₁.le⟩ ha] at ha'
  rw [h.arrive ⟨sub_pos.mpr ht₁,sub_le_self _ ht₀.le⟩ hb (ending hu) (ending hv)] at hb'
  linarith only [ha',hb',hc,complementary hp hx hr hl hu i he,
    complementary hp hx hr hl hv i he]

end PrismPair
end Loft
end Relay
end RankBand
end PMix.Fixed

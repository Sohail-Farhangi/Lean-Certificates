module

public import PMix.StampBit
public import PMix.StampPull
public import PMix.WavePair

/-! # Testing an old floor against the transported copy of one level -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


open scoped InnerProductSpace Topology
variable {E B : Set ℝ} {s r b : ℕ} {K : Fin (n+2)}

variable {t w : ℕ} {M : Fin (n+2)} {d : ℤ} {R : Finset ℕ}


theorem bit_pair (hc : P.parts.embeds s q J w K) (hb : (P.level s).Names (flag B))
    (hm : MeasurableSet B) (hl : l < P.clock s K) :
    ⟪event ((P.level q).floorSet J (w+l)),event B⟫_ℂ =
      ↑((P.level q).width J * P.bit B s K l) := by
  have hu : w+l < P.clock q J := (Nat.add_lt_add_left hl w).trans_le hc.1
  rw [event_pair ((P.level q).floor_meas hu) hm,P.bit_cut (L := (P.level q).floorSet J (w+l)) hb hl (hc.2 l hl),
    (P.level q).mass P.norm hu]

theorem entry_single (hc : P.parts.embeds s q J w K)
    (ha : a+1 < P.clock p M) (hs : p ≤ s)
    (hr : r < P.clock q J) (hl : l < P.clock s K) (hd : d + r = ↑(w+l)) :
    matrixEntry (rep (evenOrder n) P.norm)
      (event ((P.level q).floorSet J r)) (event ((P.level p).floorSet M (a+1))) d =
      ↑((P.level q).width J *
        (P.bit ((P.level p).floorSet M a) s K l -
         P.bit ((P.level p).floorSet M (a+1)) s K l)) := by
  have hu : w+l < P.clock q J := (Nat.add_lt_add_left hl w).trans_le hc.1
  have ha' := Nat.lt_of_succ_lt ha
  have h₁ := P.later_names hs (P.start_name ha')
  have h₂ := P.later_names hs (P.start_name ha)
  rw [matrixEntry,(P.level p).pull_prev P.norm ha,
    (P.level q).paired_signed P.norm d hr hu hd,inner_sub_right,
    P.bit_pair hc h₁ ((P.level p).floor_meas ha') hl,
    P.bit_pair hc h₂ ((P.level p).floor_meas ha) hl,mul_sub,Complex.ofReal_sub]

end PMix.Reversal.Chain

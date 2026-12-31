module

public import PMix.AccessFilled
public import PMix.AccessFactor

/-! # From global large-time displacement to uniform block separation -/
@[expose] public section
noncomputable section
namespace PMix.Reversal.Atlas
open PMix.Wedge PMix.Window PMix.Tree PMix.Rauzy Matrix Set Filter
open scoped Matrix Topology
variable {n : ℕ} {U : Atlas n} {ω : ℕ → Fin U.L.m} {δ : ℝ} {D : Settings U.family.A}

open MeasureTheory PMix.Zip
open PMix.Slicing
open PMix.Components PMix.Variation PMix.Observation ProbabilityTheory
open scoped ProbabilityTheory

variable {X : Type*} [MeasurableSpace X]

namespace Path
variable (P : U.Path ω) (A : U.Admitted ω D δ)
open PMix.Isolation

variable {E : Set (P.rows A 0).Points} {L a k ε R : ℝ}

theorem fill_at (hm : MeasurableSet E) (hl : (P.rows A 0).Layer E)
    (hε : 0 < ε) (hR : 0 < R)
    (hd : ∀ s : ℝ, R < s → 2*ε < (P.rows A 0).area.real ((P.rows A 0).fault E s))
    (d : ℕ) (hL : ((2:ℝ)⁻¹)^d * (2*D.B+1) ≤ L)
    (ha : 4*a ≤ (D.B⁻¹)^d*(ε*δ)) (hk : 2*k ≤ (D.B⁻¹)^d*(ε*δ)) (j : ℕ) :
    (P.rows A (j+d)).Displaced
      (Return.unwrap (P.rows A 0) (P.rows A (j+d)) (P.scale (j+d)) ⁻¹' E)
      L a k (R*P.scale (j+d)) := by
  obtain ⟨c,hc,he,F⟩ := P.factor A j d
  have G := P.from_start A j
  have hσ := A.probability (P.pt j)
  have hB : 0 < D.B := (D.stretch (P.pt j).val.2.2).pos
  let Z := Return.unwrap (P.rows A 0) (P.rows A j) (P.scale j) ⁻¹' E
  have hz : Return.unwrap (P.rows A 0) (P.rows A (j+d)) (P.scale (j+d)) ⁻¹' E =
      Return.unwrap (P.rows A j) (P.rows A (j+d)) c ⁻¹' Z := by
    rw [he]
    ext p
    simp only [Z,mem_preimage,Return.compose _ _ _ G F]
  have hδ := A.reg.rich.pos
  rw [hz]
  refine F.filled (P.rows A j) (P.rows A (j+d)) hε (A.lower_roof (P.pt j))
    (A.bounds (P.pt j)).1.2.2 (P.visits A j)
    (mul_pos hR (P.from_start A (j+d)).pos).le
    ((mul_le_mul_of_nonneg_right hc.2 (by positivity)).trans hL)
    (ha.trans (mul_le_mul_of_nonneg_right hc.1 (by positivity)))
    (hk.trans (mul_le_mul_of_nonneg_right hc.1 (by positivity)))
    (hm.preimage (Return.borel _ _ _)) (G.back_layer _ _ hl) ?_
  intro t ht _
  rw [G.fault_mass _ _ E hm]
  apply hd
  rw [lt_inv_mul_iff₀ G.pos,lt_inv_mul_iff₀ F.pos]
  rw [he] at ht
  exact (show c * (P.scale j * R) = R * (P.scale j * c) by ring).trans_lt ht

end Path
end PMix.Reversal.Atlas

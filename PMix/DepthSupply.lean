module

public import PMix.DepthPath
public import PMix.AccessUniform

/-! # A uniform supply of displaced layers over every sufficiently long path -/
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

variable {X : Type*} [MeasurableSpace X] (A : U.Admitted ω D δ)

namespace Admitted
variable {u : U.states ω} {b : ℕ → ℕ} {p : Plane} {t : ℝ}



def supplied (u v : U.states ω) (c L a k R : ℝ) : Prop :=
  let E := Return.unwrap (A.Frame u) (A.Frame v) c ⁻¹' A.target u 0
  Return (A.layout u).board (A.layout v).board c ∧
  (A.Frame v).Layer E ∧ (A.Frame v).Displaced E L a k (R*c)

theorem supply {L : ℝ} (hl : 0 < L) :
    ∃ (a k R : ℝ) (d : ℕ), 0 < a ∧ 0 < k ∧ 0 < R ∧ ∀ (P : U.Path ω) (m : ℕ), d ≤ m →
      A.supplied (P.pt 0) (P.pt m) (P.scale m) L a k R := by
  obtain ⟨ε,R,he,hr,hu⟩ := A.uniform_motion
  have hδ := A.reg.rich.pos
  have hb : 0 < D.B := zero_lt_two.trans_le D.two
  have ht : Tendsto (fun j : ℕ ↦ ((2:ℝ)⁻¹)^j * (2*D.B+1)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2:ℝ)⁻¹)
      (by positivity) (by norm_num)).mul_const (2*D.B+1)
  obtain ⟨d,hd⟩ := (ht.eventually (gt_mem_nhds hl)).exists
  let k := (D.B⁻¹)^d*(ε*δ)/4
  have hk : 0 < k := by unfold k; positivity
  refine ⟨k,k,R,d,hk,hk,hr,?_⟩
  intro P m hm
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨hm,hh,h⟩ := hu (P.pt 0) 0
  exact ⟨P.from_start A _,(P.from_start A _).back_layer _ _ hh,
    P.fill_at A hm hh he hr h d hd.le (by unfold k; linarith)
      (by unfold k at *; linarith) j⟩

end Admitted
end PMix.Reversal.Atlas

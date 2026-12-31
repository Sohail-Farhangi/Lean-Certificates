module

public import PCoeff.GateNormals
public import PCoeff.GateAlarmCost

/-! # Uniform exponential exclusion for an arbitrary array of prescribed futures -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Window.Gate

open PMix.Tree PMix.Wedge Matrix Finset Real
open scoped Matrix Classical
variable {k : ℕ} {ι : Type*} {A : ι → Square k} {x y z v : Row k} {M : Square k}
  {B δ a t c : ℝ} {m n j d : ℕ}

variable [Fintype ι] {P : Dictionary ι} {L : ℕ} {γ : ℝ}


def chain (F : ℕ → Square k) (l : ℕ) := multiply id (word F l)

def warned (A : ι → Square k) (B c : ℝ) (L : ℕ) (F : ℕ → ℕ → Square k)
    (N : ℕ → ℕ → ℕ) (u : List ι) (m : ℕ) (w : List ι) :=
  let e := u.length+m
  let l := N e m
  alarm A (normals (F e) B c m l (chain (F e) l)) (w.drop (m-m/L))

theorem screen (q : Active P A δ) (hb : 0 < B) (hl : 0 < L) :
    ∃ c : ℝ, 0 < c ∧ ∀ F N, RareTest P (warned A B c L F N) := by
  obtain ⟨γ,hγ,hr⟩ := q.rare_sign
  have hL : 0 < (L:ℝ) := by exact_mod_cast hl
  let r := γ/(2*L)
  have hp : 0 < r := by unfold r; positivity
  obtain ⟨c,K,hc,hK,hc'⟩ := normals_bound k hb hp
  refine ⟨c,hc,fun F N ↦ ⟨K,r/2,hK,by positivity,?_⟩⟩
  obtain ⟨D,hD⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop (D*L),eventually_ge_atTop L] with m hm hm' u
  have h₁ := hD (m/L) ((Nat.le_div_iff_mul_le hl).mpr hm)
  have h₂ : (m:ℝ) ≤ 2 * L * ((m/L:ℕ):ℝ) := by exact_mod_cast (block_count hl hm').2
  have h₃ : exp (-γ*((m/L:ℕ):ℝ)) ≤ exp (-r*m) := by
    rw [exp_le_exp]
    unfold r
    field_simp
    linarith only [h₂]
  unfold warned
  apply (alarm_cost (Nat.div_le_self m L) _ _ h₁).trans
  exact (mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg _)).trans (hc' _ _ _ _)

end PMix.Window.Gate

module

public import PMix.StripShade

/-! # Common shape of the finite and limiting strip tests -/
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



open PMix.Twist PMix.Sectors Period
open scoped Classical ComplexConjugate


open PMix.Twist.Hull
variable {J : ProbabilityMeasure Graph} {k : ℕ → ℕ} {f : Graph → ℝ} {F : ℕ → Graph → ℝ}

open PMix.Tower
variable {M : ProbabilityMeasure ℝ} {ρ : ProbabilityMeasure (Book (n+2))}

open PMix.Motion Stage
variable {j : ℕ} {i I K : Fin (n+2)} {r l : ℕ}


open PMix.Reversal.Strip
variable {m N : ℕ} {α β H : ℝ} {q : Graph}


def tinted (w : Row (n+2)) (I K : Fin (n+2)) (Y : Plane → ℝ)
    (N : ℕ) (α β H : ℝ) (p : Graph) :=
  if p.1.1 ∈ piece (reversal (n+1)).top w I ∧ p.2.1 ∈ piece (reversal (n+1)).top w K ∧
    Y p.1 ∈ Ico α β then shade N α β H (displacement p) else 0

def sampleY (S : ℝ) (p : Plane) := (rankAt S p : ℝ)/S

def tintNow (U : Atlas n) (ω : ℕ → Fin U.L.m) (I K : Fin (n+2)) (N : ℕ)
    (α β : ℝ) (j : ℕ) :=
  tinted (U.wAt ω j) I K (sampleY (U.scaleAt ω j)) N α β (U.rAt ω j K)

def tintLimit (u : U.states ω) (I K : Fin (n+2)) (N : ℕ) (α β : ℝ) :=
  tinted u.val.1.1 I K Prod.snd N α β (u.val.1.2 K)

theorem msampleY (S : ℝ) : Measurable (sampleY S) :=
  ((measurable_of_countable (fun r : ℕ ↦ (r:ℝ))).comp (mrank S)).div_const _

theorem tinted_mask {Y : Plane → ℝ} (hy : Measurable Y) (w : Row (n+2))
    (I K : Fin (n+2)) (N : ℕ) (α β H : ℝ) : Mask (tinted w I K Y N α β H) where
  meas := Measurable.ite ((measurableSet_Ico.preimage measurable_fst.fst).inter
    ((measurableSet_Ico.preimage measurable_snd.fst).inter
      (measurableSet_Ico.preimage (hy.comp measurable_fst)))) (shade_m _ _ _ _) measurable_const
  bound p := by
    unfold tinted
    split
    · exact shade_le _ _ _ _ _
    simp

theorem tinted_diag (w : Row (n+2)) (I K : Fin (n+2)) (Y : Plane → ℝ) (N : ℕ)
    (α β H : ℝ) {p : Graph} (hp : p.1 = p.2) : tinted w I K Y N α β H p = 0 := by
  simp only [tinted,displacement,hp,sub_self,shade_diag,ite_self]

end Admitted
end PMix.Reversal.Atlas

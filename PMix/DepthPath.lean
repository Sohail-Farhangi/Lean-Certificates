module

public import PMix.DepthScale
public import PMix.AccessWindow

/-! # Forward paths along a fixed backward history -/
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

open Admitted PMix.Back
variable (A : U.Admitted ω D δ)

set_option synthInstance.maxSize 4096


namespace Depth
variable (z : Depth U ω)

open PMix.Isolation
variable {t L ε k R a : ℝ} {i j : ℕ}

def atIndex (l : ℤ) : U.states ω :=
  ⟨(z.val l).1,by simpa only [move,zero_add] using actual_state (actual_move z.property l)⟩

def forward (b : ℕ) : U.Path ω where
  pt j := z.atIndex ((j:ℤ)-b)
  edge j := by
    have h := A.actual_link (actual_move z.property ((j:ℤ)-b))
    simp only [move,zero_add] at h
    rw [show 1+((j:ℤ)-b) = ((j+1:ℕ):ℤ)-b by omega] at h
    exact h

theorem along (b j i : ℕ) (h : j+i=b) :
    (z.forward A b).pt j = z.state i := by
  change z.atIndex ((j:ℤ)-b) = z.atIndex (-(i:ℤ))
  congr 1
  omega

theorem along_scale (b j i : ℕ) (h : j+i=b) :
    z.scale b = (z.forward A b).scale j * z.scale i := by
  induction j generalizing i with
  | zero =>
    rw [Path.scale,one_mul]
    congr 1
    omega
  | succ j ih =>
    have he : j+(i+1)=b := by omega
    rw [ih (i+1) he,Path.scale,z.along A b j (i+1) he,scale,mul_assoc]
    rfl

end Depth
end PMix.Reversal.Atlas

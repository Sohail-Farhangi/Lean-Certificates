module
public import Revision.XSBounded

/-! The L²-valued product formula for L∞ observables, including the empty family. -/
@[expose] public section
noncomputable section
namespace Katznelson.Lifting.Averaging
open Finset
open Set Filter Topology Function MeasureTheory Expressions Witness
open TopologicalSpace

open scoped ENNReal RealInnerProductSpace
open Polynomial Degree Clock Weight

variable {Z : Process} {k : ℕ}

def config (p : Fin k → Poly) (f : Fin k → Lp ℂ ∞ Z.μ) : Word Z :=
  List.ofFn fun i => (p i, rep (f i))

theorem config_ae (p : Fin k → Poly) (f : Fin k → Lp ℂ ∞ Z.μ) (n : ℤ) :
    ∀ᵐ y ∂Z.μ, Word.x (config p f) n y = ∏ i, f i (Z.R ((p i).eval n) y) := by
  have hh (w : Fin k → Poly × Signal Z) (y : Z.Y) :
      (Word.raw (List.ofFn w) n) y = ∏ i, (w i).2 (Z.R ((w i).1.eval n) y) := by
    clear p f
    induction k with
    | zero => simp [Word.raw,Signal.const]
    | succ k ih => rw [List.ofFn_succ,Word.raw_cons,Fin.prod_univ_succ,ih]
  filter_upwards [(Word.raw (config p f) n).ae,
    ae_all_iff.mpr (fun i => rep_ae (f i) ((p i).eval n))] with y hy hs
  rw [Word.x,hy,config,hh]
  exact Finset.prod_congr rfl (fun i _ => hs i)

end Katznelson.Lifting.Averaging
end

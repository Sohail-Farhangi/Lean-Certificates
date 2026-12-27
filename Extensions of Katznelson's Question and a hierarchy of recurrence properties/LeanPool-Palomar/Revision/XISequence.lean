module
public import Revision.XIMix

/-! Successive affine combinations compose in the same way as the underlying substitutions. -/
@[expose] public section
noncomputable section
namespace Katznelson.Substitutions
open Finset
open Set Filter Topology Function
open TopologicalSpace

open MvPolynomial

namespace Mix
variable {g : R} {V : Type} [AddCommGroup V] [Module ℚ V]
def push (m : Mix g) (f : R) (hf : Allowed g f) : Mix g := match m with
  | single h hh => single (h.comp f) (hh.comp hf)
  | join s a b c => join s (a.push f hf) (b.push f hf) (c.push f hf)

theorem run_push (m : Mix g) (f : R) (hf : Allowed g f) (F : R → V) :
    (m.push f hf).run F = m.run (fun u => F (u.comp f)) := by
  induction m with
  | single => rfl
  | join _ _ _ _ ha hb hc => simp only [run,push,ha,hb,hc]

def after (m n : Mix g) : Mix g := match m with
  | single h hh => n.push h hh
  | join s a b c => join s (a.after n) (b.after n) (c.after n)

theorem run_after (m n : Mix g) (F : R → V) :
    (m.after n).run F = m.run (fun f => n.run (fun u => F (u.comp f))) := by
  induction m with
  | single f hf => exact run_push n f hf F
  | join _ _ _ _ ha hb hc => simp only [run,after,ha,hb,hc]

variable {I : Type} [Fintype I]
def effect (m : Mix g) (w : I → ℕ) (p : M I) := m.run (fun f => act w f p)

theorem combine (m n : Mix g) (w : I → ℕ) (p : M I) :
    (m.after n).effect w p = m.effect w (n.effect w p) := by
  simp only [effect,run_after,Mix.map,act_comp]

theorem kill (m : Mix g) (w : I → ℕ) : m.effect w 0 = 0 := by
  simp only [effect,map_zero,constant]

theorem neutral (g : R) (w : I → ℕ) (p : M I) : (unit g).effect w p = p := act_id _ _
end Mix


end Katznelson.Substitutions
end

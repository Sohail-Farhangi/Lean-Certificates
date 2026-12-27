module
public import Revision.TBottom
public import Revision.Accuracy

/-! Finite sampling against a function of one residue is an open condition. -/
@[expose] public section
noncomputable section
namespace Katznelson.Stack
open Finset
open Set TopologicalSpace Filter Topology Function
open Hull Hull.Motion
open CentralShift DualGraph Drive
open scoped Matrix.Norms.L2Operator Tower.Chain


open Sampler CompactGrid
variable {n : ℕ}
def grid (g : Motion (X n)) (F : C(X n,ℝ)) (j m : ℕ) (x : X n) :=
  mean (fun l : Fin m => F ((g^(l.val*drum.T j)).home x))

def Balanced (c : State n) (F : C(X n,ℝ)) (ε : ℝ) :=
  ∃ j m : ℕ, 0 < m ∧ ∃ w : ZMod (drum.T j) → ℝ,
    ∀ x, |grid c.1 F j m x - w (drum.coord j x.1)| < ε

theorem grid_cont (F : C(X n,ℝ)) (j m : ℕ) :
    Continuous (fun p : State n × X n => grid p.1.1 F j m p.2) :=
  by
    unfold grid mean
    apply continuous_finsetSum
    intro l _
    apply Continuous.mul continuous_const
    exact F.continuous.comp (eval_cont (continuous_fst.fst.pow (l.val*drum.T j)) continuous_snd)

theorem tube {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [CompactSpace B]
    {c : A} {f : A × B → ℝ} (hf : Continuous f) {ε : ℝ} (h : ∀ x, f (c,x) < ε) :
    ∀ᶠ d in 𝓝 c, ∀ x, f (d,x) < ε := by
  obtain ⟨V,W,hV,_,hv,hw,hvw⟩ := generalized_tube_lemma
    (isCompact_singleton (x:=c)) isCompact_univ (isOpen_lt hf (continuous_const (y:=ε))) (by
      rintro ⟨y,x⟩ ⟨hy,_⟩
      obtain rfl := Set.mem_singleton_iff.mp hy
      exact h x)
  exact Filter.mem_of_superset (hV.mem_nhds (hv (Set.mem_singleton _)))
    (fun y hy x => hvw (show (y,x) ∈ V ×ˢ W from ⟨hy,hw (Set.mem_univ x)⟩))

theorem balance_open (F : C(X n,ℝ)) (ε : ℝ) : IsOpen {c | Balanced c F ε} := by
  rw [isOpen_iff_mem_nhds]
  rintro c ⟨j,m,hm,w,h⟩
  let A := fun p : State n × X n => |grid p.1.1 F j m p.2 - w (drum.coord j p.2.1)|
  have ho : Continuous A := ((grid_cont F j m).sub
    ((continuous_of_discreteTopology (f := w)).comp
      ((drum.coord_cont j).comp continuous_snd.fst))).abs
  exact (tube (c := c) ho h).mono fun _ hy => ⟨j,m,hm,w,hy⟩

end Katznelson.Stack
end

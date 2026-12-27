module
public import Revision.DGPlan

/-! Read the earlier heights and the distinguished clock at a common level. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


namespace Plan.Family
variable {m n : ℕ} {κ : ℝ} {O : Head m κ} {I : Plan O n} (F : I.Family)

abbrev Space := (Fin n → Spin) × (∀ i, Kit.Input (F.A i).M)

def edge (x y : F.Space) (a : Move n) :=
  (∀ i, dist (y.1 i) (twist O.S.P (lead a i)*x.1 i) < O.δ) ∧
  ∀ i, Cross (F.A i).p (F.d i) (F.A i).δ (x.2 i) (y.2 i) (lead a i) (mult a)

def dims (i : Fin n) (x : F.Space) := (F.A i).data.dim (x.2 i)
def lv := film_level F.dims O.B

theorem level_bound (x : F.Space) : 0 ≤ F.lv x ∧ F.lv x ≤ n :=
  ⟨by unfold lv film_level; positivity,film_level_high _ O.big⟩

variable {F} {x y : F.Space} {a : Move n} {k : ℕ}

theorem edge.change (h : F.edge x y a) : |F.lv y - F.lv x| ≤ speed O.top.tol := by
  refine (film_level_step F.dims ?_ O.big).trans O.slow
  exact fun i _ => ⟨(F.A i).data.next (h.2 i),(F.A i).data.prev (h.2 i)⟩

variable (F)
def ht (k : ℕ) (x : F.Space) (i : Fin n) := if i.val < k then (F.A i).data.h (x.2 i) else 0
def dial (k : ℕ) (x : F.Space) := if h : k < n then x.1 ⟨k,h⟩ else 1
variable {F}

theorem edge.tracks (h : F.edge x y a) (hx : |F.lv x-k| < 1) (i : Fin n) :
    Tracks I.T.P I.T.ν (F.ht k x i) (F.ht k y i) (early a k i) := by
  refine ⟨0,?_⟩
  by_cases hi : i.val < k
  · have hh : (i.val:ℝ) < F.lv x := by
      have : (i.val:ℝ)+1 ≤ k := by exact_mod_cast hi
      linarith [(abs_lt.mp hx).1]
    obtain ⟨u,hu,hm⟩ := film_earlier F.dims O.big hh
    simpa [ht,hi,early] using (F.A i).data.drift (h.2 i) hm hu
  simpa [early,ht,hi] using I.T.hn.le

theorem edge.clock (h : F.edge x y a) (k : ℕ) :
    dist (F.dial k y) (twist O.S.P (current a k)*F.dial k x) < O.δ := by
  by_cases hk : k < n
  · simpa [dial,hk,current] using h.1 ⟨k,hk⟩
  simpa [dial,hk,current] using O.pos

end Plan.Family

end Katznelson.DualGraph
end

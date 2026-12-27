module
public import Revision.DGScene

/-! At a nonterminal level one of the prefix arrays is bright. At the terminal level the sum of the chosen indices encodes the rotation. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


namespace Plan.Family
variable {m n : ℕ} {κ : ℝ} {O : Head m κ} {I : Plan O n} (F : I.Family)

def lights (k : ℕ) (x : F.Space) (d : Fin n → ℤ) (i : Fin n) :=
  if i.val ≤ k then (F.A i).data.lum (x.2 i) (d i) else 0

def bits (x : F.Space) (d : Fin n → ℤ) (i : Fin n) :=
  (F.A i).data.f (x.2 i) (d i)

def raw (k : ℕ) (x : F.Space) (d : Fin n → ℤ) :=
  if k < n then I.block.g (F.lights k x d) (F.bits x d) else twist I.core.s (∑ i, d i)

variable {F} {k : ℕ} {x y : F.Space} {d d' : Fin n → ℤ} {a : Move n}

theorem bright (hk : k < n) (hx : |F.lv x - k| < 1) (hd : ∀ i, |d i| ≤ (I.D:ℤ)) :
    Peaked (F.lights k x d) := by
  refine ⟨fun i => ?_,?_⟩
  · unfold lights
    split
    · exact (F.A i).data.bound _ _
    · exact ⟨le_rfl,zero_le_one⟩
  have hh : F.lv x < (k:ℝ)+1 := by linarith [(abs_lt.mp hx).2]
  obtain ⟨j,hj,h⟩ := film_lower F.dims O.big (i := ⟨k,hk⟩) hh
  exact ⟨j,by rw [lights,ite_eq_left hj]; exact (F.A j).data.full h _ (hd j)⟩

theorem edge.raw_ok (h : F.edge x y a) (hx : |F.lv x-k| < 1) (hy : |F.lv y-k| < 1)
    (hd : ∀ i, |d i| ≤ (I.D:ℤ)) (hd' : ∀ i, |d' i| ≤ (I.D:ℤ))
    (he : ∀ i : Fin n, i.val ≤ k → d' i = d i + lead a i) :
    dist (F.raw k y d') (twist I.core.s (mult a) * F.raw k x d) ≤ I.core.tol := by
  by_cases hk : k < n
  · simp only [raw,ite_eq_left hk]
    refine I.block.ok _ _ _ _ _ (bright hk hx hd) (bright hk hy hd') ?_ ?_
    · intro i
      by_cases hi : i.val ≤ k
      · rw [lights,lights,ite_eq_left hi,ite_eq_left hi,he i hi]
        exact (F.A i).data.slow (h.2 i) _
      simpa [lights,hi] using I.block.pos.le
    intro i hp hq
    by_cases hi : i.val ≤ k
    · simp only [lights,ite_eq_left hi,he i hi,bits] at hp hq ⊢
      exact (F.A i).data.turn (h.2 i) _ hp hq
    simp [lights,hi] at hp
  have hh : (∑ i, d' i) = mult a + ∑ i, d i := by
    have hs : ∑ i, lead a i = mult a := by cases a <;> simp [lead,mult]
    simp_rw [show ∀ i, d' i = d i + lead a i from fun i => he i (by omega)]
    rw [sum_add_distrib,hs,add_comm]
  rw [raw,raw,ite_eq_right hk,ite_eq_right hk,hh,twist_add,dist_self]
  exact I.core.pos.le

end Plan.Family

end Katznelson.DualGraph
end

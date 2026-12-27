module
public import Revision.XQBend
public import Revision.YRModulus

/-! No ambiguity after recentering a jointly intersective family, even after adjoining zero. -/
@[expose] public section
noncomputable section
namespace Katznelson.Progression
open Finset
open Set Filter Topology Function
open TopologicalSpace

open Hull Drive RightGroup Polynomial

open Lifting.Averaging.Positive
variable {F : List Pol}

theorem bend_unique (h : JointRoot F) (a : ℤ) {p q : Pol} (hp : p ∈ 0 :: F) (hq : q ∈ 0 :: F)
    (he : bend p a = bend q a) : p = q := by
  have hs : ∀ n : ℤ, p.eval n - q.eval n = p.eval a - q.eval a := by
    intro n
    have hh := congrArg (Polynomial.eval (n-a)) he
    rw [bend_eval,bend_eval,add_sub_cancel] at hh
    omega
  let z := p.eval a - q.eval a
  obtain ⟨n,hn⟩ := h (z.natAbs+1) (by omega)
  have hb (r : Pol) (hr : r ∈ 0 :: F) : (↑(z.natAbs+1 : ℕ) : ℤ) ∣ r.eval n := by
    rcases List.mem_cons.mp hr with rfl|hr
    · simp
    exact hn r hr
  have hv := dvd_sub (hb p hp) (hb q hq)
  rw [hs] at hv
  have hz : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hv (by rw [Int.natAbs_natCast]; unfold z; omega)
  apply Polynomial.funext
  intro k
  exact sub_eq_zero.mp ((hs k).trans hz)


end Katznelson.Progression
end

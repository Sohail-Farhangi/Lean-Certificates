module

public import PCoeff.PrismParity

/-! # Endpoint systems: connectedness and independent edge labels -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Pairs

variable {e : Arrow (Fin k)}

structure Net (p : Rows (Fin k)) where
  wire : Fin k → V k
  links : ∀ i, Link (wire i)
  lift : ∀ x : Fin k → Bit, ∃ y : V k, ∀ i, wire i ⬝ᵥ y = x i
  vanish : ∀ y : V k, (∀ i, wire i ⬝ᵥ y = 0) → ∀ a b, y a = y b
  metric : ∀ i j, Reads (form p i j) (wire i ⬝ᵥ wire j)

namespace Net
variable (N : Net p)

theorem injective : Function.Injective N.wire := by
  intro a b h
  by_contra he
  obtain ⟨y,hy⟩ := N.lift (Pi.single a 1)
  have hh := hy a
  rw [h,hy] at hh
  simp [Ne.symm he] at hh

theorem outside (hk : 4 ≤ k) (x y : V k) (hx : Link x) (hy : Link y) :
    ∃ a, (x+y) a = 0 := by
  obtain ⟨u,v,rfl⟩ := hx
  obtain ⟨w,z,rfl⟩ := hy
  let s : Finset (Option (Fin k)) := {u,v,w,z}
  have hs : s.card ≤ 4 := by
    exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
      ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le w {z}).trans (by simp)))))
  obtain ⟨a,ha⟩ : ∃ a, a ∉ s := by
    by_contra! he
    have hh : s = Finset.univ := Finset.eq_univ_of_forall he
    rw [hh,Finset.card_univ,Fintype.card_option,Fintype.card_fin] at hs
    omega
  simp only [s,Finset.mem_insert,Finset.mem_singleton,not_or] at ha
  exact ⟨a,by simp [point,ha.1,ha.2.1,ha.2.2.1,ha.2.2.2]⟩

include N in
theorem simple (hk : 4 ≤ k) : Simple p := by
  intro i j he
  have hv : ∀ t, N.wire t ⬝ᵥ (N.wire i + N.wire j) = 0 := by
    intro t
    have hh := N.metric t i
    rw [basis_form,he,← basis_form] at hh
    rw [dotProduct_add,hh.unique (N.metric t j),cancel_bit]
  obtain ⟨a,ha⟩ := outside hk _ _ (N.links i) (N.links j)
  apply N.injective
  funext b
  have ht := (N.vanish _ hv b a).trans ha
  rw [Pi.add_apply] at ht
  exact add_right_cancel (ht.trans (cancel_bit _).symm)

end Net

end Pairs
end Prism
end PMix.Fixed

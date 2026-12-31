module

public import PCoeff.Location
public import PCoeff.Prune

/-! # The finite dictionaries testing the two sides of the root -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure

variable {ι X : Type*} {G : Gauge ι} {W : ℝ → Window ι X} {u p q : ℝ}


def Enough (G : Gauge ι) (W : Window ι X) (p : ℝ) : Prop :=
  ∀ q : ℕ, 0 < q → ∀ᶠ n in atTop,
    ∃ s : Finset (Word ι (n*q)), ↑s ⊆ W.safe (n*q) ∧ 1 < ∑ w ∈ s, G.wt p w

def Removes (G : Gauge ι) (W : Window ι X) (p : ℝ) : Prop :=
  ∃ n : ℕ, 0 < n ∧ ∃ F : Finset (Word ι n),
    (↑F : Set _) ⊆ (W.allow n)ᶜ ∧ G.K * G.mass (↑F : Set (Word ι n))ᶜ p < 1

structure Cuts (G : Gauge ι) (W : ℝ → Window ι X) (u : ℝ) : Prop where
  loc : G.a < root G W u ∧ IsRoot G W u (root G W u)
  below : ∀ p ∈ Ico G.a (root G W u), Enough G (W u) p
  above : ∀ p ∈ Ioc (root G W u) G.b, Removes G (W u) p

namespace Data
variable (D : Data G W)
include D

theorem cuts : ∀ᶠ u in 𝓝[>] (0:ℝ), Cuts G W u := by
  filter_upwards [D.estimates,D.room] with u he hu
  have hr := hu.2.1
  have hz := hu.2.2
  refine ⟨hu,?_,?_⟩
  · intro p hp q hq
    have hx : p ∈ Icc G.a G.b := ⟨hp.1,hp.2.le.trans hr.2⟩
    have ht : 0 < value (G.Z (W u).safe p) := hz.symm.trans_lt (he.strict hx hr hp.2)
    filter_upwards [((he.estimate p hx).multiple hq).eventually (lt_mem_nhds ht),
      eventually_gt_atTop 0] with n hn hn'
    apply finite_witness G hx
    by_contra! hlo
    have hv := (he.estimate p hx).pos (n*q)
    exact (not_lt_of_ge (div_nonpos_of_nonpos_of_nonneg
      (Real.log_nonpos hv.le hlo) (Nat.cast_nonneg _))) hn
  intro p hp
  have hx : p ∈ Icc G.a G.b := ⟨hr.1.trans hp.1.le,hp.2⟩
  have ht : value (G.Z (W u).safe p) < 0 := (he.strict hr hx hp.1).trans_eq hz
  obtain ⟨n,hn,h⟩ := (he.estimate p hx).negative.mp ht
  have hk := zero_lt_one.trans_le G.K_ge
  obtain ⟨F,hF,hc⟩ := G.prune hx (E := (W u).allow n) ((lt_div_iff₀' hk).mpr h)
  exact ⟨n,hn,F,hF,(lt_div_iff₀' hk).mp hc⟩

end Data
end Pressure
end PMix.Fixed

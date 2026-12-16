module
public import Katznelson.ProbeLog
public import Katznelson.ProbeRoad

/-! A single array gives approximate potentials simultaneously for all choices of bounded real charges. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r M d s k W R L : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]
    {I Y : Type} [Fintype I] [DecidableEq I] [AddCommGroup Y]
    {c : I → ℝ} {a : I → Y} {u : Y → Grid q}

def Heights (s d M R W : ℕ) (u : Y → Grid q) (a : I → Y) (ν : ℝ) :=
  ∀ c : I → ℝ, (∀ i, |c i| ≤ 1) →
  ∃ h : Grid q → Y → ℝ,
    (∀ x x', Horiz q s d M x x' → ∀ y, |h x' y - h x y| ≤ ν) ∧
    ∀ x y i, Active R W u a (x,y) → Active R W u a (x,y+a i) →
      |h x (y+a i) - h x y - c i| ≤ ν

theorem potentials (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    (hf : Free a (2*(L+W))) (hL : 0 < L) (hmesh : (4*m:ℕ)*(L*(4/(M:ℝ))) ≤ 1)
    {ν : ℝ} (hν : 0 < ν) (hcost : k * (2*(W:ℝ)+2) ≤ ν*L)
    (hu : ¬Bad (R+1) (scenario q s d W k L a) u) :
    Heights s d M R W u a ν := by
  intro c hc
  have hlim : Tolls.Limited (Road s d M W R u a c) L ν := by
    intro f e ht
    by_contra! he
    exact hu (logged hc hf hmesh ht (hcost.trans_lt he))
  obtain ⟨h,hh⟩ := Tolls.heights hL hν (bounded hc) reverse hlim
  refine ⟨fun x y => h (x,y),fun x x' he y => ?_,fun x y i h₁ h₂ => ?_⟩
  · simpa only [sub_zero] using hh _ _ _ (horizontal hq hM he y)
  exact hh _ _ _ (vertical x y i h₁ h₂)

end Katznelson.Probes
end

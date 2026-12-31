module

public import PCoeff.WingCross
public import PCoeff.ThreadDual
public import PCoeff.GateReach
public import PCoeff.GateNormals
public import PCoeff.GateChain

/-! # The central height and the forbidden slab normals -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

open PMix.Window.Gate
variable {x y z : Row S.base.dim} {c V β : ℝ}


def Anchored (Y : ℤ → Box S) (x : Row S.base.dim) : Prop :=
  ∀ l : ℕ, ∃ y : Row S.base.dim, (∀ j, 0 ≤ y j) ∧ 0 < total y ∧
    y ᵥ* prod Y (1-l) l = x

def future (Y : ℤ → Box S) (j : ℕ) := op S (Y (1+j))

def Guarded (Y : ℤ → Box S) (x : Row S.base.dim) (B c β : ℝ) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∀ v ∈ normals (future Y) B c m m (prod Y 1 m),
    exp (β*m) ≤ |x ⬝ᵥ v|

theorem Anchored.pos (ha : Anchored Y x) : 0 < total x := by
  obtain ⟨y,_,hy,he⟩ := ha 0
  have hyx : y = x := by simpa [prod,clip,word,multiply] using he
  rwa [← hyx]

theorem slab_normal (Y : ℤ → Box S) (m : ℕ) (z : Row S.base.dim) :
    Slab (prod Y 1 m) z (normal (prod Y 1 m) z) := by
  have : NeZero S.base.dim := ⟨by have := S.four; omega⟩
  obtain ⟨δ,ha⟩ := all_growth S
  rw [← as_chain]
  exact normal_ok (chain_adm (δ := δ) (fun i _ ↦ ha.adm _)).nonneg
    (chain_big (δ := δ) (fun i _ ↦ ha.adm _)) z

end Wings

end Thread

end PMix.Fixed

module

public import PCoeff.ThreadRich
public import PCoeff.ThreadLoss
public import PCoeff.DeckSustain
public import PCoeff.AbsoluteChannel
public import PCoeff.AbsoluteBundleGe

/-! # Ordinary rays: a joint geometric and arithmetic specification -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} (S : Shining π) {K L T ρ : ℝ} {n : ℕ}

abbrev Box (S : Shining π) := Bundle (Gaps S.row S.L S.R)

structure Wings (K L T : ℝ) (n : ℕ) where
  alphabet : Type
  [fin : Fintype alphabet]
  item : alphabet → Box S
  pos : 0 < n
  price : ∀ i, roof _ (item i).word ≤ K*n
  δ : ℝ
  wide : Wide (S.base.bundle item) δ
  test : Spec (S.base.bundle item)
  N : ℕ
  allows : Bool → Set (ℕ → alphabet)
  clear : ∀ b ω, ω ∈ allows b → ∀ m ≥ N, ∀ j,
    let w := readWord b (Window.segment ω j m)
    test.clear m w ∧ exp (m*T) < second (multiply (S.base.bundle item) w)
  law : ∀ b, Incidence.Rich (k-1) (L/n)
    (param S.cut S.standard item b '' allows b)

attribute [instance] Wings.fin

end Thread

end PMix.Fixed

module

public import PCoeff.DeckSample
public import PCoeff.AbsoluteBundles

/-! # Selection of uniformly inexpensive packets of arbitrarily fast returns -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Absolute
open PMix.Fixed.Suspend PMix.Rauzy PMix.Window Matrix Finset
open scoped Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {e f : Arrow (Fin k)}
  {l v : List (Arrow (Fin k))} {x y z : Fin k → ℝ} {t : ℝ} {i j : Fin k}

variable {s : Finset (Fin k)}

namespace Frame
variable (B : Frame p)

open PMix.Wedge

open PMix.Fixed.Order PMix.Fixed.Return PMix.Marker
variable {a b : Fin k} {L R : List (Fin k)} {A J : List (Arrow (Fin k))} (C : Cut p A J)

open PMix.Fixed.Radial.Plant PMix.Fixed.Deck PMix.Tree
variable {ι η : Type} {δ : ℝ} {n : ℕ}

theorem fast_stock {a₀ : ℝ} (D : Margin p A J a₀)
    (h : Axis p a b L R) (hne : L ≠ R) (hc : Clean (A++J))
    (hl : B.Lit J) (hk : 4 ≤ B.dim) :
    ∃ R : ℝ, ∀ t : ℝ, ∀ N, ∃ n ≥ N,
      ∃ (η : Type) (_ : Fintype η) (F : Packet (Gaps p A J) η n),
        F.Cheap (gauge C D) R ∧ ∀ j, t < second (B.bundle F.item j) := by
  obtain ⟨ε,he,hr⟩ := B.abundance C D h hne hc hl hk
  refine ⟨max (gauge C D).cap (Real.log ε⁻¹),fun t N ↦ ?_⟩
  obtain ⟨n,hn,ht⟩ := hr t (N+1)
  obtain ⟨η,f,F,hf,hg⟩ := Packet.sample _ he (by omega : 0 < n) ht
  refine ⟨n,by omega,η,f,F,hf,fun j ↦ ?_⟩
  rw [B.bundle_eq C h.1]
  exact hg j

end Frame

end Absolute

end PMix.Fixed

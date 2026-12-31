module

public import PCoeff.WordUpper

/-! # Finite word tests and boundary decompositions -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology
namespace PMix.Fixed

namespace Pressure


open scoped Classical

variable {ι : Type*} {n m r : ℕ}

/-- Concatenations, including the case of a prescribed resulting length. -/
def join (r : ℕ) (E : Set (Word ι m)) (F : Set (Word ι n)) : Set (Word ι r) :=
  {w | ∃ h : m+n = r, ∃ u ∈ E, ∃ v ∈ F, w ∘ Fin.cast h = Fin.append u v}

def edge (A : Language ι) (bad : ∀ j : ℕ, Set (Word ι (2*j+1))) (r j : ℕ) :=
  join r (bad j) (A (r-(2*j+1))) ∪ join r (A (r-(2*j+1))) (bad j)

structure Test (B A : Language ι) (bad : ∀ j : ℕ, Set (Word ι (2*j+1))) : Prop where
  subset : ∀ n, B n ⊆ A n
  safe : ∀ {m n} (u : Word ι m) (v : Word ι n), u ∈ B m → v ∈ B n →
    Fin.append u v ∈ B (m+n)
  necessary : ∀ {m n} (u : Word ι m) (v : Word ι n), Fin.append u v ∈ A (m+n) →
    u ∈ A m ∧ v ∈ A n
  charge : ∀ n, A n ⊆ B n ∪ ⋃ j ∈ Finset.range ((n+1)/2), edge A bad n j

namespace Gauge
variable (G : Gauge ι) {p : ℝ}

theorem mass_join (hp : p ∈ Icc G.a G.b) (h : m+n = r)
    (E : Set (Word ι m)) (F : Set (Word ι n)) :
    G.mass (join r E F) p ≤ G.K * G.mass E p * G.mass F p := by
  subst r
  apply G.mass_upper hp
  rintro u v ⟨_,w,hw,z,hz,he⟩
  have h' : (u,v) = (w,z) := (Fin.appendEquiv (α := ι) m n).injective he
  cases h'
  exact ⟨hw,hz⟩

end Gauge
end Pressure
end PMix.Fixed

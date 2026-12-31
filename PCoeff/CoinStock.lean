module

public import PCoeff.WordCover
public import PCoeff.WordUpper
public import PCoeff.Data

/-! # Mass of lists in a prescribed length slice -/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Coin
open PMix.Fixed.Pressure Real
open scoped Classical
variable {ι : Type*} {n m l r N j d : ℕ} {E F U : Set (List ι)} (G : Gauge ι)


def pool (n : ℕ) (E : Set (List ι)) : Set (Word ι n) := {w | List.ofFn w ∈ E}

def stock (n : ℕ) (E : Set (List ι)) := G.mass (pool n E) G.b

theorem top_mem : G.b ∈ Icc G.a G.b := ⟨G.ab.le,le_rfl⟩

theorem stock_nn (n : ℕ) (E : Set (List ι)) : 0 ≤ stock G n E :=
  G.mass_nn _ _

theorem all (n : ℕ) : stock G n Set.univ = G.mass (Set.univ : Set (Word ι n)) G.b := rfl

theorem incl (h : E ⊆ F) : stock G n E ≤ stock G n F :=
  G.mass_subset (top_mem G) (fun _ hw ↦ h hw)

theorem cup (E F : Set (List ι)) (n) : stock G n (E ∪ F) ≤ stock G n E + stock G n F :=
  G.mass_union (top_mem G) (pool n E) (pool n F)

theorem lower (he : m+n = r)
    (h : ∀ u ∈ E, u.length = m → ∀ v ∈ F, v.length = n → u ++ v ∈ U) :
    stock G m E * stock G n F ≤ stock G r U := by
  subst r
  apply G.mass_lower (top_mem G)
  intro u hu v hv
  change List.ofFn (Fin.append u v) ∈ U
  rw [List.ofFn_fin_append]
  exact h _ hu (List.length_ofFn) _ hv (List.length_ofFn)

theorem upper (he : m+n = r)
    (h : ∀ u : List ι, u.length = m → ∀ v : List ι, v.length = n →
      u ++ v ∈ U → u ∈ E ∧ v ∈ F) :
    stock G r U ≤ G.K * stock G m E * stock G n F := by
  subst r
  apply G.mass_upper (top_mem G)
  intro u v hw
  change List.ofFn (Fin.append u v) ∈ U at hw
  rw [List.ofFn_fin_append] at hw
  exact h _ List.length_ofFn _ List.length_ofFn hw

end Coin

end PMix.Fixed

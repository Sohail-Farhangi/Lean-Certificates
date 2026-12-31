module

public import PCoeff.RankAperiodic
public import PCoeff.RankRun

/-! # Elapsed times and the order of the ends of two words -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Relay
variable {j o h : ℕ} {g v : Fin k → ℝ} {e : ℝ}

theorem cost_mono (hp : p.Valid) (hx : ∀ i, 0 < x i) (hg : ∀ i, 0 < g i)
    (hu : follows p x U a b) (hv : follows p x V a c)
    (hn : U.length ≤ V.length) : Edge.cost g U ≤ Edge.cost g V := by
  induction U generalizing V a with
  | nil =>
    have he : vector ([] : List (Fin k)) = 0 := by ext; simp [vector,visits]
    rw [Edge.cost,he,dotProduct_zero]
    exact Edge.cost_nn hg V
  | cons i U ih =>
    cases V with
    | nil => simp at hn
    | cons j V =>
      rw [follows] at hu hv
      have he := piece_unique hx hu.1 hv.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      rw [show i::U = [i]++U from rfl,show i::V = [i]++V from rfl,
        Edge.cost_add,Edge.cost_add]
      exact add_le_add le_rfl (ih hu.2 hv.2 (by simpa using hn))

theorem later (hp : p.Valid) (hx : ∀ i, 0 < x i) (hz : ∀ i, 0 < height p z i)
    (ha : a ∈ base x) (hu : Run p x f n d a) (hv : Run p x g l d b)
    (hh : height p z ⬝ᵥ f = height p z ⬝ᵥ g) (hb : (p.iet x)^[m+1] a = b) :
    n < m+1+l := by
  obtain ⟨W,hw,hl,_⟩ := orbit_word hp hx ha (m+1)
  rw [hb] at hw
  obtain ⟨U,hU,rfl,rfl⟩ := hu
  obtain ⟨V,hV,rfl,rfl⟩ := hv
  by_contra! hn
  have h' := cost_mono hp hx hz (follow_add hw hV) hU (by simpa [hl] using hn)
  have hc : Edge.cost (height p z) U = Edge.cost (height p z) V := hh
  rw [Edge.cost_add,hc] at h'
  have he := Edge.cost_zero hz (le_antisymm (by linarith only [h'])
    (Edge.cost_nn hz W))
  simp [he] at hl

end Relay
end RankBand
end PMix.Fixed

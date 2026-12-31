module

public import PMix.RecoverFloor

/-! # Complete spectral floor expansions at every later stage -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}


def expansion (hp : p ≤ q) (ha : a < P.clock p I) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep (evenOrder n) P.norm (up j)) t
      (event ((P.level p).floorSet I a)) (P.parts.rows p t q) where
  initial := I
  initialHeight := P.clock p I
  height_pos := P.parts.pos _ _
  offset := a
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := fun J ↦ P.parts.occ p q J I
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.parts.rows_eq p q t J I
  recover := P.recover hp ha

theorem expands (ha : a < P.clock p I) :
    Expands (height A h ω) (P.parts.rows p) p (fun j ↦ rep (evenOrder n) P.norm (up j))
      (event ((P.level p).floorSet I a)) := by
  intro q hq t
  exact ⟨P.expansion hq ha t,P.clock_high q,fun x J ↦ P.parts.rows_eq p q x J I⟩

end PMix.Reversal.Chain

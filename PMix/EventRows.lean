module

public import PMix.SelectedLevels
public import PMix.SignalRows

/-! # Arbitrary unions of levels and their Fourier rows -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Columns PMix.Tree Matrix Finset PMix.Motion PMix.Sampling
open MeasureTheory Filter PMix.Cascade PMix.Cuts PMix.Tower
open scoped Classical
namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)


variable {p q a u : ℕ} {I J : Fin (n+2)}



variable {l : ℕ}


variable {E : Set ℝ}


def expansion_event (hs : E ⊆ Set.Ico 0 1) (he : (P.level q).Names (flag E)) (t : ℝ) :
    Tower.FloorExpansion (fun j ↦ rep (evenOrder n) P.norm (up j)) t
      (event E) (P.matrixRow E t q) where
  initial := 0
  initialHeight := 1
  height_pos := Nat.one_pos
  offset := 0
  height := P.clock q
  bottom := fun J ↦ event ((P.level q).floorSet J 0)
  occ := P.sieve E q
  pulse := (P.level q).pulse P.norm
  area := (P.level q).pulse_area P.norm
  row := fun J ↦ P.matrix_entry E q t J 0
  recover := P.recover_selected hs he

theorem expands_event (hs : E ⊆ Set.Ico 0 1) (he : (P.level p).Names (flag E)) :
    Expands (height A h ω) (P.matrixRow E) p (fun j ↦ rep (evenOrder n) P.norm (up j))
      (event E) := by
  intro q hq t
  exact ⟨P.expansion_event hs (P.later_names hq he) t,P.clock_high q,fun x J ↦
    P.matrix_entry E q x J 0⟩

theorem event_factors {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∃ τ b : ℝ, ∀ p : ℕ, ∀ E : Set ℝ, (P.level p).Names (flag E) →
      ∀ t : ℝ, Tower.Factors (P.matrixRow E t) (fault (height A h ω) ε t) p K t τ b := by
  obtain ⟨d,hc⟩ := P.common
  have hb := D.two
  have hd := P.regular.rich.pos
  refine ⟨d+2,ε / D.B ^ d,δ / D.B ^ (d+2),?_⟩
  intro p E he t
  refine ⟨by omega,by positivity,by positivity,?_⟩
  intro s hs q hq J
  exact ⟨_,P.matrix_factor he hs hq t J,fun h hf ↦ P.strict hc hε hq h hf J⟩

end PMix.Reversal.Chain

module

public import PCoeff.IslandRamp
public import PCoeff.IslandEntryHits

/-! # A single conditional test for all entrance windows -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Islands
open Finset PMix.Window PMix.Fixed.Beds
open scoped Classical
variable {Q P : ℕ → ℕ} {K b n m i j s : ℕ} {β : Type} (Y : ℤ → β)

open PMix.Tree PMix.Window.Mixed PMix.Wedge PMix.Lineage Matrix Real
open scoped Matrix
variable {k : ℕ} {A : β → Square k} {h : Row k} {δ a η t : ℝ}
    {ω : ℕ → β} {D : Settings A} {H : ℕ → Row k}

open PMix.Window.Gate
variable {ι : Type} {g : ι → β} {w : ℕ → ι} {L l : ℕ} {σ c ζ : ℝ}


variable [Fintype ι] {U : Dictionary ι}

theorem entrances (T : Layout Q P K) (gr : Growth A δ) (hg : ∀ s, LatticeAction (A s))
    (hh : Direction δ h) (hu : Active U (A ∘ g) δ) (D : Settings A)
    (hs : 0 < σ) (hr : Ramp (A ∘ Y) Q σ) :
    ∃ ζ a η : ℝ, 0 < ζ ∧ 0 < a ∧ 0 < η ∧
      ∃ E, RareTest U E ∧ ∀ w, Avoids E w →
        AtEntry Q P K (height A h (insertAt Y Q P (g ∘ w))) D.B ζ a η := by
  obtain ⟨c,η,ζ,L,q,hq⟩ := tune hu D.two hs
  obtain ⟨F,N,hf,hn⟩ := design Y T hr
  have hc := q.cost
  refine ⟨ζ,c/2,η,q.frac,by positivity,q.rad,_,hq F N,fun w hw ↦ ?_⟩
  let y := insertAt Y Q P (g ∘ w)
  filter_upwards [q.gap,hn,Gate.safe hw] with m hm hn' hw' b n i sl hb he t ht
  have hl := sl.fits
  have hm' : m ≤ 2*Q i := by have := sl.room; omega
  obtain ⟨hj,hj'⟩ := hn' i hm'
  have hw'' := hw' (P i) (hm'.trans ((gap_ge Q K i).trans (T.first i)))
  rw [hf] at hj' hw''
  obtain ⟨h₀,h₁⟩ := q.scales gr.adm D.stretch hh hb he ht
  have hz : Direction δ (height A h y (P i)) := hh.image (Admissible.words gr.adm _)
  exact q.retain (l:=N (P i) m) (by omega) he (entry_hits Y T gr hg hh q rfl hm' hj hw'' h₀
    (hm _ _ (mul_nonneg (abs_nonneg _) hz.pos.le) h₁ hj'))

end Islands

end PMix.Fixed

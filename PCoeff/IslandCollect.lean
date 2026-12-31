module

public import PCoeff.IslandAlarm

/-! # Putting the sparse, entry and interior screens together -/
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


variable [Fintype ι] [Fintype β] {U : Dictionary ι}

theorem collect (T : Layout Q P K) (q : Ready (Mixed.image U.iid (fun _ ↦ g)) A h δ)
    (ha : Active U (A ∘ g) δ) (hs : 0 < σ) (hr : Ramp (A ∘ Y) Q σ)
    (hu : Uniform (A ∘ Y)) (B : ℝ) :
    ∃ E, RareTest U E ∧ ∀ w, Avoids E w →
      ∃ D : Settings A, B ≤ D.B ∧ Fit D δ h (insertAt Y Q P (g ∘ w)) := by
  obtain ⟨D,hD,hx⟩ := Mixed.screen U g B q
  obtain ⟨ζ,a,r,hζ,h₁,h₂,E,he,hw⟩ := entrances Y T q.rich q.lattice q.dir ha D hs hr
  refine ⟨_,(hx (plan Y Q P)).union he,fun w h' ↦ ?_⟩
  have hv : AtEntry Q P K (height A h (insertAt Y Q P (g ∘ w))) D.B ζ a r := by
    apply hw
    filter_upwards [h'] with n hn b hh
    exact hn b (.inr hh)
  have hy : SparseHits D h (plan Y Q P) (insertAt Y Q P (g ∘ w)) := by
    change SparseHits D h (plan Y Q P) (Mixed.read g (plan Y Q P) w)
    apply checks
    filter_upwards [h'] with n hn b hh
    exact hn b (.inl hh)
  obtain ⟨d,s,hd,ht,hi⟩ := interior Y q.rich q.dir
    (fun _ _ h ↦ prescribed Y T (g ∘ w) h) hu hζ D
  obtain ⟨u,v,hv',hr',hf⟩ := merge Y T hy hζ h₁ h₂ hd ht hv hi
  obtain ⟨R,hR,hfit⟩ := rescue_fit Y T q.rich q.lattice q.dir hy hv' hr' hf
  exact ⟨R,hR.symm ▸ hD,hfit⟩

end Islands

end PMix.Fixed

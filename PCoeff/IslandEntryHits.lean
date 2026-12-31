module

public import PCoeff.IslandFree
public import PCoeff.GateBounds
public import PCoeff.GateMove

/-! # A sign-passing free suffix forces the required hits after entry -/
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


theorem entry_hits (T : Layout Q P K) (gr : Growth A δ) (hg : ∀ s, LatticeAction (A s))
    (hh : Direction δ h) (q : Tune k D.B δ σ c η ζ L)
    (hy : ω = insertAt Y Q P (g ∘ w)) (hm : m ≤ 2*Q i) (hl : l ≤ m)
    (hp : passes (A ∘ g) D.B c L w m (P i) (future Y A Q i) l)
    (h₀ : ‖t • height A h ω (P i)‖ ≤ exp (c*m))
    (h₁ : 4 * k * (D.B^(m/L))^2 < δ * (|t| * total (height A h ω (P i))) *
      second (chain (future Y A Q i) l)) :
    c*m < ((hits (height A h ω) η t (P i) l).card:ℝ) := by
  have hk := gr.dim
  have : NeZero k := ⟨by omega⟩
  let d := m/L
  let u := segment ω (P i-d) d
  have hd := (Nat.div_le_self m L).trans hm
  have he : d ≤ P i := hd.trans ((gap_ge Q K i).trans (T.first i))
  have hs := Stretch.words gr.adm D.stretch u
  rw [show u.length = d from seg_len ..] at hs
  have hu : Direction δ (height A h ω (P i-d)) := hh.image (Admissible.words gr.adm _)
  refine foothold gr.pos q.cost q.eta hl hu (Admissible.words gr.adm u) hs
    ?_ ?_ h₀ h₁ (fun _ _ ↦ gr.adm _) (fun _ _ ↦ ⟨D.stretch _,hg _⟩) ?_ hp
  · unfold u
    rw [hy]
    exact leading_free Y T hd
  · have ht := height_add A h ω (P i-d) d
    rw [Nat.sub_add_cancel he] at ht
    exact ht
  intro j hj
  have ho : On Q P i (P i+j) := by unfold On; omega
  rw [height_next,hy,prescribed Y T _ ho,future,
    show ((P i+j:ℕ):ℤ) - mid Q P i = -(Q i:ℤ)+j by unfold mid; omega]

end Islands

end PMix.Fixed

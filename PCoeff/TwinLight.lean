module

public import PCoeff.AbsoluteLight
public import PCoeff.TwinSuffix
public import PCoeff.AbsoluteFace
public import PCoeff.AbsoluteRank

/-! # Strengthening the channel construction by a second band estimate -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Order
open PMix.Rauzy
variable {k : ℕ} {p q r : Rows (Fin k)} {e : Arrow (Fin k)}
  {l : List (Arrow (Fin k))} {x : Fin k → ℝ} {u : ℝ} {a b i : Fin k}
  {A B V W : List (Fin k)}

open Matrix Finset
open scoped Matrix
variable {j : Fin k} {v : List (Arrow (Fin k))}

open PMix.Fixed.Suspend
variable {s : Side} {y z : Fin k → ℝ}


open PMix.Marker

def EquippedBoth (p : Rows (Fin k)) (a b : Fin k) (U V : List (Arrow (Fin k))) (u : ℝ) :=
  (∀ x ∈ slice V, Distinct p b x u) ∧
    ∀ z ∈ Return.source p U, ∃ g, u ≤ g ∧ TwinBand p a b z g

theorem Axis.light_both (h : Axis p a b A B) (hk : 2 ≤ k) :
    ∃ T : Absolute.Frame p, ∃ U V, Return.Cut p U V ∧ Clean (U++V) ∧ Swept p U ∧ T.Lit V ∧
      ∀ᶠ d in 𝓝[>] (0:ℝ), EquippedBoth p a b U V d := by
  obtain ⟨l₀,hl₀,hf₀⟩ := h.private_loop
  obtain ⟨u,hu,hG⟩ := Absolute.generic_after h hl₀
  let l := l₀++u
  have hl : Walk p l p := hl₀.append hu
  obtain ⟨T,hT⟩ := Absolute.brighten hl hG
  have hf (x) (hx : ∀ i, 0 < x i) : privateWidth p b (product ℝ l *ᵥ x) := by
    rw [show l = l₀++u by rfl,product_append,← mulVec_mulVec]
    exact hf₀ _ (hu.product_pos hx)
  obtain ⟨v,hv,hv'⟩ := loop_positive h.standard
  have hu := hl.append hv
  have hp : ∀ i j, 0 < product ℝ (l++v) i j := fun i j ↦ (hv' i j).trans_le (entry_right _ _ _ _)
  have C : Return.Cut p (l++v) (l++v) :=
    ⟨hk,standard_arena h.standard,hu,hu,hp,hp⟩
  obtain ⟨w,hw,hs,hg⟩ := h.twin_suffix C
  have : NeZero k := C.ne
  obtain ⟨U,V,L,R,D,hD,hS,hL,hR,rfl,rfl⟩ :=
    wrapped hk h.standard (hu.append hw)
      (fun i j ↦ (hp i j).trans_le (entry_left _ _ _ _)) ⟨_,_,rfl,hu,hw,hp,hs⟩
  refine ⟨T,_,_,D,hD,hS,?_,?_⟩
  · simp only [List.append_assoc]
    apply T.lit hT
    exact fun i j ↦ (hv' i j).trans_le (entry_left _ _ _ _)
  have hn := prefix_distinct hl (hv.append (hw.append hR))
    (fun i j ↦ (hv' i j).trans_le (entry_left _ _ _ _)) hf
  filter_upwards [hn,(eventually_lt_nhds (inv_pos.mpr (Speed.length_pos w))).filter_mono
    nhdsWithin_le_nhds] with d hd he
  refine ⟨by simpa only [List.append_assoc] using hd,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [act_append hL (hu.append hw) h.1 hx]
  obtain ⟨g,hg',hb⟩ := hg _ ⟨_,act_base hL h.1 hx,rfl⟩
  exact ⟨g,he.le.trans hg',hb⟩

end Order

end PMix.Fixed

module

public import PMix.TrailPiece

/-! # Crossing the same seam in nearby charts -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology Matrix
namespace PMix.Reversal
open PMix.Wedge PMix.Window PMix.Rauzy PMix.Sectors PMix.Variation PMix.Zip

variable {n : ℕ} {h x : Row (n+2)} {σ δ : ℝ}

variable {w r : Row (n+2)} {p q : Plane} {l : List (Fin (n+2))}

variable {K : Subfield ℝ} {e : K} {B : Board e (n+1)} (C : B.Rows)

variable {J : Type*} {F : Filter J} {W Rr : J → Row (n+2)} {Z : J → Plane} {i : Fin (n+2)}

include C in
theorem fixed_step (fw : Tendsto W F (𝓝 B.w))
    {u : J → ℝ} {z : ℝ} (fu : Tendsto u F (𝓝 z)) (hz : z ∉ K)
    (hi : z ∈ piece (reversal (n+1)).top B.w i) :
    Tendsto (fun j ↦ (reversal (n+1)).iet (W j) (u j)) F (𝓝 ((reversal (n+1)).iet B.w z)) ∧
      (reversal (n+1)).iet B.w z ∉ K := by
  have h := reversal_valid (n+1)
  rw [h.iet_apply B.pos hi]
  constructor
  · have fl := ((Figure.position_cont (reversal (n+1)).top i).tendsto _).comp fw
    have fb := ((Figure.position_cont (reversal (n+1)).bottom i).tendsto _).comp fw
    have hw : ∀ᶠ j in F, ∀ k, 0 < W j k := eventually_all.mpr fun k ↦
      (tendsto_pi_nhds.mp fw k).eventually (Ioi_mem_nhds (B.pos k))
    refine (fu.add (fb.sub fl)).congr' ?_
    filter_upwards [hw,fixed_piece C fw fu hz i] with j hwj hfj
    exact (h.iet_apply hwj (hfj.mpr hi)).symm
  · change z + (R (reversal (n+1)) B.w i - L (reversal (n+1)) B.w i) ∉ K
    rw [(positions C).1,(positions C).2]
    intro hk
    apply hz
    simpa only [add_sub_cancel_right] using K.sub_mem hk (K.sub_mem (B.kR i) (B.kL i))

end PMix.Reversal

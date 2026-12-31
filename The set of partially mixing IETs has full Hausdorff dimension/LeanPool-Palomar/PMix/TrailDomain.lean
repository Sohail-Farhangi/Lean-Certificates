module

public import PMix.TrailPiece

/-! # Eventual membership in the moving suspension -/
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
theorem fixed_domain (fw : Tendsto W F (𝓝 B.w)) (fr : Tendsto Rr F (𝓝 B.r))
    (fz : Tendsto Z F (𝓝 p)) (hu : p.1 ∉ K) (hv : p.2 ∉ K) :
    ∀ᶠ j in F, Z j ∈ domain (W j) (Rr j) ↔ p ∈ domain B.w B.r := by
  have hf : ∀ᶠ j in F, ∀ i, (Z j).2 ∈ Ico 0 (Rr j i) ↔ p.2 ∈ Ico 0 (B.r i) := by
    refine eventually_all.mpr fun i ↦ fixed_Ico tendsto_const_nhds
      (tendsto_pi_nhds.mp fr i) fz.snd_nhds ?_ ?_
    · exact fun h ↦ hv (h.symm ▸ K.zero_mem)
    exact fun h ↦ hv (h.symm ▸ B.kr i)
  filter_upwards [hf,eventually_all.mpr (fixed_piece C fw fz.fst_nhds hu)] with j hj kj
  simp only [domain,Set.mem_ofPred_eq]
  exact exists_congr fun i ↦ and_congr (kj i) (hj i)

end PMix.Reversal

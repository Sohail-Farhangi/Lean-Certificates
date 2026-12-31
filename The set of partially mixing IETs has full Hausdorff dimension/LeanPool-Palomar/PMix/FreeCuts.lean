module

public import PMix.ChainParts
public import PMix.BaseFlat

/-! # No connections, from complete finite towers with arbitrarily small bases -/
@[expose] public section
noncomputable section
open PMix.Wedge PMix.Window PMix.Rauzy Matrix Filter
open scoped Topology
namespace PMix.Rauzy

def FreeCuts {d : ℕ} (p : Rows (Fin d)) (x : Fin d → ℝ) :=
  ∀ b ∈ base x, 0 < b → (∃ j, b = position p.bottom x j) →
    ∀ m : ℕ, ¬ ∃ j, (p.iet x)^[m] b = position p.top x j

theorem free_of_returns {d : ℕ} {p : Rows (Fin d)} {x : Fin d → ℝ}
    (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hr : ∀ ε : ℝ, 0 < ε → ∃ v y, Walk p v p ∧ Widths v x y ∧ total y < ε) :
    FreeCuts p x := by
  intro b hb hb' h₁ m h₂
  have hs := hp.stairs_letterwise hx hb h₁ h₂
  obtain ⟨ε,he,hf⟩ := stairs_flat (p.iet x) b m
  obtain ⟨v,y,hv,hw,hy⟩ := hr ε he
  have h := hv.flat hp hw hs (fun u hu ↦ hf u ⟨hu.1,hu.2.trans hy⟩) b hb
  exact (stairs_jump (p.iet x) m hb').ne h.symm

end PMix.Rauzy

namespace PMix.Reversal.Chain

variable {n : ℕ} {ι : Type*} {A : ι → Square (n+2)} {h x : Row (n+2)} {δ σ : ℝ}
    {ω : ℕ → ι} {D : Settings A} (P : Chain x D δ σ h ω)

theorem link_widths {p q : ℕ} {v : List (Arrow (Fin (n+2)))}
    (he : (P.level q).word = (P.level p).word ++ v)
    (hv : Walk (reversal (n+1)) v (reversal (n+1))) :
    Widths v (P.level p).width (P.level q).width := by
  let U := P.level p
  let V := P.level q
  apply hv.width_iff.mpr
  refine ⟨V.positive,?_⟩
  apply Matrix.mulVec_injective_of_isUnit (U.path.product_isUnit ℝ)
  change V.word = U.word ++ v at he
  change product ℝ U.word *ᵥ U.width = product ℝ U.word *ᵥ product ℝ v *ᵥ V.width
  rw [← (U.path.width_iff.mp U.cut).2,mulVec_mulVec,← product_append,← he]
  exact (V.path.width_iff.mp V.cut).2

theorem no_connections (p : ℕ) :
    FreeCuts (reversal (n+1)) (P.level p).width := by
  refine free_of_returns ((P.level p).path.valid (even_valid n)) (P.level p).positive ?_
  intro ε he
  obtain ⟨q,hq,hl⟩ := ((eventually_ge_atTop p).and
    (P.mesh_zero.eventually (gt_mem_nhds he))).exists
  obtain ⟨v,hh,hv⟩ := P.link hq
  exact ⟨v,_,hv,P.link_widths hh hv,hl⟩

end PMix.Reversal.Chain

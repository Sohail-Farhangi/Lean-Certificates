module

public import PCoeff.ThreadFace
public import PCoeff.TapeLimits
public import PCoeff.PlantStability

/-! # The unused continuation does not affect a ray parameter -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck
variable {k : ℕ} {r : Rows (Fin k)} {A J : List (Arrow (Fin k))}
  (C : Cut r A J) (hs : Standard r) (hc : Clean (A++J)) {a : ℝ} (M : Margin r A J a)
  {Y : ℤ → Bundle (Gaps r A J)} {ι η : Type} {i : ℤ} {b : Bool}

open Real
variable {Z : ℤ → Bundle (Gaps r A J)} {j : ℤ}
    {f : ι → Bundle (Gaps r A J)} {ω : ℕ → ι}

theorem length_floor (f : ι → Bundle (Gaps r A J)) (w : List ι) :
    w.length ≤ (w.flatMap (fun i ↦ List.ofFn (f i).word)).length := by
  induction w with
  | nil => exact le_rfl
  | cons i w ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,List.length_ofFn]
    have := (f i).pos
    omega

include M hc in
theorem equal (h : Along Y f i b ω) (h' : Along Z f j b ω) :
    point C hs Y i b = point C hs Z j b := by
  let V := face C hs hc M b
  refine sub_eq_zero.mp (norm_le_zero_iff.mp
    (ge_of_tendsto (exp_decay V.D V.positive) (Eventually.of_forall fun m ↦ ?_)))
  have hv (X : ℤ → Bundle (Gaps r A J)) (s : ℤ) (hx : Along X f s b ω) :
      point C hs X s b ∈ V.tile
        ((readWord b (word ω m)).flatMap (fun i ↦ List.ofFn (f i).word)).get := by
    have he := unroll_patch X (beginAt b s m) m
    rw [start] at he
    have hu := Site.congr_word (fun w ↦ V.tile w)
      ((he.trans (hx.patch_read m)).trans (List.ofFn_get _).symm)
    rw [← hu]
    exact point_tile C hs hc M X s b _
  have ht := length_floor f (readWord b (word ω m))
  rw [Deck.read_length,length_word] at ht
  exact (V.diameter _ _ (hv Y i h) _ (hv Z j h')).trans
    (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (Nat.cast_le.mpr ht) (neg_nonpos.mpr V.positive.le))) V.bound)

end Thread

end PMix.Fixed

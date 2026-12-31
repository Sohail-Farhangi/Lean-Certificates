module

public import PCoeff.RainTile
public import PCoeff.EdgeCycle

/-! # Cycling a fixed-count run inside one label -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed



namespace RankBand
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
open scoped Matrix
variable {k n m l : ℕ} {p : Rows (Fin k)} {x z f : Fin k → ℝ} {i j : Fin k}
  {a b c d r s t u v y : ℝ} {T : ℝ → ℝ} {U V : List (Fin k)}


namespace Harbor
open Traverse Traverse.Region
variable {q r : Rows (Fin k)} {e : Arrow (Fin k)} {M : List (Arrow (Fin k))}
  {y v : Fin k → ℝ} {N : ℕ}

namespace Rain
variable {F G : Set ℝ}


theorem cycle_run (hp : p.Valid) (hx : ∀ i, 0 < x i) (hn : 0 < n)
    (ha : a ∈ piece p.top x i) (hb : a-d ∈ piece p.top x i) :
    Run p x f n d a ↔ Run p x f n d (p.iet x a) := by
  rw [Run,Run,show p.iet x a-d = p.iet x (a-d) by
    rw [hp.iet_apply hx ha,hp.iet_apply hx hb]; ring]
  constructor
  · rintro ⟨U,hf,hl,hv⟩
    cases U with
    | nil => simp at hl; omega
    | cons j U =>
      rw [follows] at hf
      have he := piece_unique hx ha hf.1 (hp.2.2 i).1 (hp.2.2 j).1
      subst j
      refine ⟨U++[i],follow_add hf.2 ?_,by simpa using hl,by rwa [cycle_vector]⟩
      exact ⟨hb,rfl⟩
  rintro ⟨U,hf,hl,hv⟩
  induction U using List.reverseRecOn with
  | nil => simp at hl; omega
  | append_singleton U j _ =>
    obtain ⟨c,hc,hj,he⟩ := take_last hf
    obtain ⟨hij,hb'⟩ := unique_pre hp hx hj hb he
    subst j; subst c
    exact ⟨i::U,⟨ha,hc⟩,by simpa using hl,by rwa [cycle_vector] at hv⟩

end Rain
end Harbor
end RankBand
end PMix.Fixed

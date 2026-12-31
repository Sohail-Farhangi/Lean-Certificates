module

public import PCoeff.Scale
public import PCoeff.Orders

/-! # One-sided loss bounds and transfer to the four dimensions -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

variable {k : ℕ} {u v : ℝ} {g : Bool} {π : Equiv.Perm (Fin k)}

variable {F H : ℝ → ℝ≥0∞} {c : ℝ}

/-- Lower bound on loss, i.e. an upper bound on dimension. -/
def AtLeast (k : ℕ) (F : ℝ → ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → t < c → ∀ᶠ u in 𝓝[>] (0:ℝ), (F u).toReal ≤ ambient k - t*scale k u

def AtMost (k : ℕ) (F : ℝ → ℝ≥0∞) (c : ℝ) : Prop :=
  ∀ t : ℝ, c < t → ∀ᶠ u in 𝓝[>] (0:ℝ), ambient k - t*scale k u ≤ (F u).toReal

theorem expansion (hc : 0 < c) (h₁ : AtLeast k F c) (h₂ : AtMost k F c) :
    Expansion k F c := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro b hb
    obtain ⟨t,ht,ht'⟩ := exists_between (max_lt hc hb)
    obtain ⟨ht₁,ht₂⟩ := max_lt_iff.mp ht
    filter_upwards [unit_small,h₁ t ht₁ ht'] with u hu he
    exact ht₂.trans_le ((le_div_iff₀ (scale_pos k hu)).mpr (by linarith))
  intro b hb
  obtain ⟨t,ht,ht'⟩ := exists_between hb
  filter_upwards [unit_small,h₂ t ht] with u hu he
  exact ((div_le_iff₀ (scale_pos k hu)).mpr (by linarith)).trans_lt ht'

theorem extremal (hk : 4 ≤ k) (hc : 0 < c)
    (hp : AtLeast k (P k false) c) (hd : AtMost k (D k true) c)
    (hlo : ∀ u, D k true u ≤ F u) (hhi : ∀ u, F u ≤ P k false u) :
    Expansion k F c := by
  have htop (u) := P_ne_top (g:=false) (u:=u) (by omega : 1 ≤ k)
  apply expansion hc
  · intro t ht ht'
    filter_upwards [hp t ht ht'] with u hu
    exact (ENNReal.toReal_mono (htop _) (hhi _)).trans hu
  intro t ht
  filter_upwards [hd t ht] with u hu
  exact hu.trans (ENNReal.toReal_mono (ne_top_of_le_ne_top (htop _) (hhi _)) (hlo _))

theorem four (hk : 4 ≤ k) (hc : 0 < c)
    (hp : AtLeast k (P k false) c) (hd : AtMost k (D k true) c) (g : Bool) :
    Expansion k (P k g) c ∧ Expansion k (D k g) c := by
  have h (u) : P k g u ≤ P k false u := by
    cases g
    · exact le_rfl
    exact dimension_genuine_le _ _ _
  exact ⟨extremal hk hc hp hd (fun u ↦ (dimension_genuine_le _ _ _).trans (D_le_P k g u)) h,
    extremal hk hc hp hd (fun _ ↦ dimension_genuine_le _ _ _)
      (fun u ↦ (D_le_P k g u).trans (h u))⟩

end PMix.Fixed

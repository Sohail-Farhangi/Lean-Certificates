module

public import PMix.ZipCuts

/-! # Seam data for a suspension viewed over a shorter section -/
@[expose] public section
noncomputable section
namespace PMix.Zip
open PMix.Rauzy PMix.Sectors Set
open scoped Matrix

variable {α X : Type*} [DecidableEq α] {H : Motion X} {P : ℝ → ℝ → X} {d : ℝ}
    {p q : Rows α} {x y a b : α → ℝ} {e : Arrow α}

abbrev L (p : Rows α) := position p.top
abbrev R (p : Rows α) := position p.bottom
def roof (p : Rows α) (a : α → ℝ) (i : α) := L p a i - R p a i

def West (H : Motion X) (P : ℝ → ℝ → X) (d x y : ℝ) :=
  ∀ u ∈ Ioc 0 d, H.move (-u) (P x y) = P (x-u) y

structure Chart (H : Motion X) (P : ℝ → ℝ → X) (d : ℝ) (p : Rows α)
    (x a : α → ℝ) : Prop where
  pos : ∀ i, 0 < roof p a i
  above : ∀ i, 0 ≤ L p a i
  below : ∀ i, R p a i ≤ 0
  over : ∀ i u, u ∈ Ico 0 (x i) → ∀ t,
    P (L p x i + u) (roof p a i + t) = P (R p x i + u) t
  along : ∀ i u s t, u ∈ Ico 0 (x i) → u+s ∈ Ico 0 (x i) →
    t ∈ Ico 0 (roof p a i) →
    H.move s (P (L p x i + u) t) = P (L p x i + (u+s)) t
  top : ∀ i t, t ∈ Ico 0 (L p a i) → West H P d (L p x i) t
  bottom : ∀ i t, t ∈ Ico (R p a i) 0 → West H P d (R p x i) t

theorem Chart.bottom_along (C : Chart H P d p x a) {i : α} {u s t : ℝ}
    (hu : u ∈ Ico 0 (x i)) (hs : u+s ∈ Ico 0 (x i))
    (ht : t ∈ Ico (-roof p a i) 0) :
    H.move s (P (R p x i + u) t) = P (R p x i + (u+s)) t := by
  rw [← C.over i _ hu,← C.over i _ hs,C.along]
  · exact hu
  · exact hs
  exact ⟨by linarith [ht.1],by linarith [ht.2]⟩

end PMix.Zip

module

public import PCoeff.JetMark
public import PCoeff.JetCollide

/-! # Only k endpoint labels are needed on a first excursion -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed









namespace Defect
open PMix.Rauzy PMix.Zip Suspend Edge PMix.Fixed.Clock
variable {X : Type*} [MeasurableSpace X] [MeasurableEq X] {μ : Measure X} [IsFiniteMeasure μ]
  {W : Axes μ} {k : ℕ} {p : Rows (Fin k)} {x z : Fin k → ℝ} {i j : Fin k}
  {d K M s t a b u v y : ℝ} {P : ℝ → ℝ → X}

open PMix.Fixed.Order
variable {m : Marks p} {g e : ℝ}

open scoped Matrix
variable {f : Fin k → ℝ} {hm : Measurable (Function.uncurry P)}
  {Z : Floor W p x z d P} {q : X} {r : ℝ} {w : List (Fin k)}


variable {r₀ : Rows (Fin k)} {e₀ : Arrow (Fin k)} {A : Set X} {G F : Set ℝ}
  {a₀ b₀ z₀ : Fin k → ℝ} {j₀ i₀ : Fin k} {s₀ : ℝ}

namespace Riding

open Prism.Hinge.Strand PMix.Sectors
variable {H : Motion X} {B C : List (Fin k)} {o : Fin k}

open Prism.Hinge
variable {c : ℝ} {U V : List (Fin k)}

open Absolute.Frame PMix.Window
variable {n m₁ : Fin k}


namespace Jet
variable {l : Fin k} {N : ℕ}


open Keel
variable {h τ : ℝ} {M₁ M₂ : ℕ}

omit [MeasurableEq X] [IsFiniteMeasure μ]

open Wake
variable {w₁ w₂ ρ θ : ℝ}


theorem integral_apart (hv : v ∈ band u a b M₁) (hs : s ∈ band u a b M₂)
    (hm : M₁ < M₂) (hn : M₂ < N) {n : ℤ} (hb : b = n*g)
    (ha : N*|a-b| < |g|) (he : ∃ m : ℤ, s-v = m*g) : False := by
  obtain ⟨h₁,h₂⟩ := consecutive hv hs hm hn
  obtain ⟨m,hm'⟩ := he
  let j := m-((M₂:ℤ)-M₁)*n
  have hj : (s-u-(M₂+1)*b)-(v-u-(M₁+1)*b) = j*g := by
    unfold j
    push_cast
    rw [hb]
    linarith only [hm']
  have ht := h₂.trans_lt ha
  rw [hj,abs_mul] at ht
  have hj' : j ≠ 0 := fun hj' ↦ h₁ (sub_eq_zero.mp (hj.trans (by rw [hj',Int.cast_zero,zero_mul]))).symm
  have hl : 1 ≤ |(j:ℝ)| := by
    have h : 1 ≤ |j| := Int.add_one_le_of_lt (abs_pos.mpr hj')
    exact_mod_cast h
  exact ht.not_ge (le_mul_of_one_le_left (abs_nonneg _) hl)

def Free (W : Axes μ) (P : ℝ → ℝ → X) (p : Rows (Fin k)) (x : Fin k → ℝ)
    (i : Fin k) (y t τ u a b : ℝ) (n : ℕ) :=
  ∀ m : Fin n, Clear W P p x i y t τ (max (u+m.val*a+b) (u+(m.val+1)*a))

theorem match_color (Z : Floor W p x z d P) (hτ : 0 ≤ τ)
    (hy : y ∈ Ico 0 (height p z i)) (ht : 0 ≤ t)
    (hk : k < N) (hs : suite (x i) (buffer |p.jump x i| (height p z i) τ) u a b N)
    {j : ℤ} (hb : b = j*p.jump x i) (ha : N*|a-b| < |p.jump x i|)
    (hf : Free W P p x i y t τ u a b N) :
    ∃ m : Fin N, color W P p x i y t (u+m.val*a+b) = color W P p x i y t (u+(m.val+1)*a) := by
  by_contra! hc
  have he : 0 ≤ buffer |p.jump x i| (height p z i) τ := by
    unfold buffer; have hh := Z.high i; positivity
  have he' : |a-b| ≤ buffer |p.jump x i| (height p z i) τ := by
    have hn : 1 ≤ (N:ℝ) := by exact_mod_cast ((Nat.zero_le _).trans_lt hk)
    unfold buffer
    exact ((le_mul_of_one_le_left (abs_nonneg _) hn).trans ha.le).trans
      (le_mul_of_one_le_left (abs_nonneg _)
        (le_add_of_nonneg_left (div_nonneg hτ (Z.high _).le)))
  have aux (m : Fin N) : ∃ v, v ∈ band u a b m.val ∧
      room (x i) (buffer |p.jump x i| (height p z i) τ) v ∧
      ∃ j, Seen W P p x i y t τ (buffer |p.jump x i| (height p z i) τ) v j := by
    obtain ⟨hu,hv⟩ := hs m
    have hd : u+(m.val+1)*a-(u+m.val*a+b) = a-b := by ring
    obtain ⟨v,hm,l,hl⟩ := mark Z (hu.mem he) (hv.mem he) hy ht (hc m) (hf m) (hd.symm ▸ he')
    exact ⟨v,hm,hu.between hv hm,l,hl⟩
  choose f hf' hF β hβ using aux
  obtain ⟨m,n,hne,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt β (by simpa using hk)
  have h₁ := hβ m
  rw [heq] at h₁
  rcases lt_or_gt_of_ne hne with h|h
  · exact integral_apart (hf' m) (hf' n) h n.isLt hb ha (collide Z hτ (hF m) (hF n) (hF m) hy h₁ (hβ n))
  exact integral_apart (hf' n) (hf' m) h m.isLt hb ha (collide Z hτ (hF n) (hF m) (hF n) hy (hβ n) h₁)

end Jet
end Riding
end Defect
end PMix.Fixed

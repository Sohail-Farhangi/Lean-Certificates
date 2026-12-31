module

public import PCoeff.LayerPost
public import PCoeff.LayerCounts

/-! # One labeled copy containing the starting point -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Prism
open PMix.Rauzy Suspend PMix.Fixed.Clock PMix.Fixed.Order Matrix
open scoped Classical Matrix
variable {k : ℕ} {p q r : Rows (Fin k)} {i j o w : Fin k}
  {z x : Fin k → ℝ} {A B : List (Fin k)} {l : List (Arrow (Fin k))}

namespace Hinge
open Edge Traverse.Region
variable {s t a b c d : ℝ} {G F : Set ℝ} {U V : List (Fin k)}

variable {v : Fin k → ℝ}

namespace Rank
open Finset
variable {m n : ℕ} {f g h u y : Fin n → ℝ} {A' B' : Fin n → Fin k}

variable {T : ℝ → ℝ} {P Q R : Fin (n+1) → ℝ}

variable {X Y : Fin k → ℝ}

variable {N : ℕ} {L : Fin (N+1) → ℝ} {D : Fin (n+1) → Fin k} {E : Fin (N+1) → Fin k}

variable {φ : Fin (N+1) ≃ Fin (n+1) × Fin m}


theorem select (φ : Fin (N+1) ≃ Fin (n+1) × Fin m)
    (hp : p.Valid) (hx : ∀ i, 0 < x i)
    (hP : March (p.iet x) P d) (hg : Gap P a) (hd : 0 < d) (ho : d < a) (hl : m*d < a)
    (hL : March (p.iet x) L b) (hb : 0 ≤ b)
    (ha : ∀ i, P i ∈ piece p.top x (D i)) (he : ∀ i, L i ∈ piece p.top x (E i))
    (hv : vector (List.ofFn E) = (m:ℝ) • vector (List.ofFn D)) :
    ∃ R : Fin (n+1) → ℝ, L 0 ∈ Set.range R ∧ (∀ i, R i ∈ piece p.top x (D i)) ∧
      ∀ i, p.iet x (R i) ≤ R (finRotate _ i) ∧
        (R (finRotate _ i) ∉ Icc (L 0-b) (L 0) → p.iet x (R i) = R (finRotate _ i)) := by
  obtain ⟨σ,hσ⟩ := sorted (stamp φ P d) L
  have hin := stamp_inj φ hg hd hl
  have hs : Aligned (stamp φ P d) (fun i ↦ P (φ i).1) :=
    fun _ _ h ↦ stamp_key hg hd hl h.le
  have hc := copyLabels hp hx hin hs (A':=letters φ D) (fun i ↦ ha _) (B':=E ∘ σ)
    (fun i ↦ he (σ i)) hσ ((repeats φ hv).permute σ)
  have hr (i) : (L ∘ σ) i ∈ piece p.top x (D (φ i).1) := by
    change _ ∈ piece p.top x (letters φ D i)
    rw [hc]; exact he _
  have hh := compare hL hb σ (roll φ) (hin.comp (roll φ).injective)
    (fun i j hij ↦ hσ _ _ hij) (post hp hx hP hg hd ho hl ha hr hσ)
  let c := φ (σ.symm 0)
  refine ⟨fun i ↦ L (σ (φ.symm (i,c.2))),⟨c.1,?_⟩,?_,?_⟩
  · simp [c]
  · intro i; simpa using hr (φ.symm (i,c.2))
  intro i
  simpa [roll] using hh (φ.symm (i,c.2))

end Rank

end Hinge

end Prism
end PMix.Fixed

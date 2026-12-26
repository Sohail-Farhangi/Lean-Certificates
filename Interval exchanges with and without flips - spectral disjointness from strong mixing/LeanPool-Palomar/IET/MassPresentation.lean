module

public import IET.MassSystem
public import IET.MassDelta

/-! # Presenting a normalized skew-product orbit by its word hierarchy -/

@[expose] public section
noncomputable section
namespace IET.Mass

open IET.Boundary IET.Hierarchy IET.Prefix Filter MeasureTheory Set
open scoped Topology Matrix

variable {Z Γ α ι : Type*} [AddCommGroup Γ] [Fintype ι] [DecidableEq ι]

/-- All geometric data at the source, with phase coordinates at future
states given in the same marked lattice. The widths p are the original
lengths before multiplying each level by its expansion b. -/
structure Presentation (α : Type*) (r : Z → Γ →+ ℝ) (S : Z → Z)
    (T : Z × Phase Γ → Z × Phase Γ) (F : ℕ → Z × Phase Γ → Matrix ι ι ℂ) (z : Z) where
  g : ι → α → ℤ
  f : ℕ → ι → List ι
  p : ℕ → ι → ℝ
  π : (α → ℤ) →+ Γ
  θ : Phase (α → ℤ)
  D : ℕ → Γ ≃+ Γ
  ψ : ℕ → Phase Γ
  b : ℕ → ℝ
  widths : Widths f p
  pos : ∀ n i, 0 < p n i
  letters : ∀ i, 0 < r z (π (g i))
  injective : Function.Injective (r z)
  scale : ∀ n, 0 < b n
  grows : Tendsto b atTop atTop
  clock : ∀ n v, r (S^[n] z) v = r z (D n v) / b n
  phases : ∀ n χ, T^[n] (z, χ) = (S^[n] z, phaseMap (D n) (ψ n) χ)
  realize : ∀ n χ, F n (z, χ) =
    normalized (product π θ χ g (towerWords f n)) (fun j => b n * p n j) (p 0) (b n)

variable {r : Z → Γ →+ ℝ} {z : Z} {S : Z → Z} {T : Z × Phase Γ → Z × Phase Γ}
  {F : ℕ → Z × Phase Γ → Matrix ι ι ℂ}

def Presentation.initial (P : Presentation α r S T F z) (n : ℕ) :
    InitialProduct (α → ℤ) (r z) (fun χ => F n (z, χ)) where
  g := P.g
  words := towerWords P.f n
  w j := P.b n * P.p n j
  v := P.p 0
  b := P.b n
  π := P.π
  θ := P.θ
  positive := P.scale n
  letters := P.letters
  targets i := (mul_pos (P.scale n) (P.pos n i)).le
  sources := P.pos 0
  widths i := by
    simpa only [mul_div_cancel_left₀ _ (P.scale n).ne'] using P.widths.all_levels i n
  realize := P.realize n

variable {m : Measure (Phase Γ)} {G : Z × Phase Γ → Matrix ι ι ℂ} {H : ℝ}

/-- The orbit data for scalar normalization are consequences of the
matrix covariance and the fibrewise strip in gauged coordinates. -/
def Presentation.orbit (P : Presentation α r S T F z)
    (hi : ∀ n i j, Integrable (fun χ => G (S^[n] z, χ) i j) m)
    (hs : ∀ v, matrixCoeff m (fun χ => G (z, χ)) v ≠ 0 → |r z v| ≤ H)
    (hc : ∀ᵐ χ ∂m, ∀ n, G (T^[n] (z, χ)) = F n (z, χ) * G (z, χ) * (F n (z, χ))ᴴ) :
    AtOrbit α ι m S r H (fun p => (G p).trace) z where
  g := P.g
  f := P.f
  p := P.p
  π := P.π
  θ := P.θ
  J χ := ungauge (P.p 0) (G (z, χ))
  D := P.D
  ψ := P.ψ
  b := P.b
  widths := P.widths
  heights := P.letters
  injective := P.injective
  grows := P.grows
  clock := P.clock
  integrable n := integrable_finsetSum _ fun i _ => hi n i i
  entries := ungauge_integrable (P.p 0) _ (hi 0)
  strip := ungauge_strip (P.p 0) _ (r z) H hs
  covariance n := by
    filter_upwards [hc] with χ hχ
    have he := hχ n
    rw [P.phases, P.realize] at he
    exact trace_transport_gauged P.π P.θ χ P.g (towerWords P.f n)
      (fun i => mul_pos (P.scale n) (P.pos n i)) (P.pos 0) (P.scale n)
      (fun i => (mul_div_cancel_left₀ (P.p n i) (P.scale n).ne').symm) _ _ he

end IET.Mass
end

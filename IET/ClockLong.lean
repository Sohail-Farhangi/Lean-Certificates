module

public import IET.ClockReverse

/-!
# Long products along a marked tower

All matrices here are over the original Laurent ring. No separation between
the nonzero heights is assumed. The kernel matrices are lifts to redundant
endpoint coordinates: the action on those coordinates need only be correct on
the image of the kernel embedding.
-/

@[expose] public section
noncomputable section

namespace IET.Slide

open IET.Coefficient IET.Vertex IET.Prefix
open scoped Matrix

variable {ι Δ F : Type*} [AddCommGroup Δ] [Field F] [DecidableEq ι]
  {u v u' v' : List ι} {w : ι → List ι}

theorem Moves.identity (u v : List ι) : Moves u v u v (fun i => [i]) := by
  simpa using Moves.rename u v (Equiv.refl ι)

omit [DecidableEq ι] in
theorem labels_nontrivial (φ : Laurent Δ →+* F) (hi : Function.Injective φ) (g : ι → Δ)
    {i : ι} (hg : g i ≠ 0) : labels φ g i ≠ 1 := by
  classical
  intro h
  have he : φ (AddMonoidAlgebra.single (g i) 1) = φ (AddMonoidAlgebra.single 0 1) := by
    rw [← label_val,h,single_zero_one,map_one,Units.val_one]
  have hc := congrArg (fun a : Laurent Δ => a.coeff (g i)) (hi he)
  simp [hg] at hc

variable [Fintype ι]

omit [DecidableEq ι] [Fintype ι] in
theorem nontrivial_iff (q : ι → Fˣ) : (∃ i, q i ≠ 1) ↔ cob q ≠ 0 := by
  constructor
  · rintro ⟨i,hi⟩ h
    exact hi (Units.ext (sub_eq_zero.mp (congrFun h i)))
  · intro hc
    by_contra! h
    exact hc (by ext; simp [cob,h])

theorem Moves.next_nontrivial (m : Moves u v u' v' w) (φ : Laurent Δ →+* F)
    (g : ι → Δ) (hq : ∃ i, labels φ g i ≠ 1) : ∃ i, labels φ (next g w) i ≠ 1 := by
  rw [nontrivial_iff,← B_cob]
  exact fun hz => (nontrivial_iff _).mp hq
    ((Matrix.mulVec_injective_iff_isUnit.mpr (m.B_unit φ g))
      (hz.trans (Matrix.mulVec_zero _).symm))

structure Tower (ι : Type*) [DecidableEq ι] (f : ℕ → ι → List ι) where
  top : ℕ → List ι
  bot : ℕ → List ι
  upper : ∀ n, OrderList (top n)
  lower : ∀ n, OrderList (bot n)
  move : ∀ n, Moves (top n) (bot n) (top (n+1)) (bot (n+1)) (f n)

variable {f : ℕ → ι → List ι} (T : Tower ι f)

omit [Fintype ι] in
theorem Tower.moves (n : ℕ) :
    Moves (T.top 0) (T.bot 0) (T.top n) (T.bot n) (towerWords f n) := by
  induction n with
  | zero => exact Moves.identity _ _
  | succ n ih => exact ih.comp (T.move n)

variable (φ : Laurent Δ →+* F) (g : ι → Δ) (hq : ∃ i, labels φ g i ≠ 1)

theorem Tower.kernel_family :
    ∃ A : ℕ → Matrix (ι × Bool) (ι × Bool) (Laurent Δ),
      (∀ n i j v, (A n i j).coeff v ∈ ({0,1} : Set ℂ)) ∧
      ∀ n y, ((A n).map φ) *ᵥ coordinates (T.upper 0) (T.lower 0) hq y =
        coordinates (T.upper n) (T.lower n) ((T.moves n).next_nontrivial φ g hq)
          ((T.moves n).kernelMap φ g (T.upper 0) (T.lower 0) (T.upper n) (T.lower n) y) := by
  choose A hA hB using fun n => (T.moves n).kernel_matrix φ g (T.upper 0) (T.lower 0)
    (T.upper n) (T.lower n) hq ((T.moves n).next_nontrivial φ g hq)
  exact ⟨A,hA,hB⟩

theorem Tower.kernel_menu {Y : Type*} [TopologicalSpace Y] (C : Set ℕ) (u : ℕ → Y) :
    ∃ A : ℕ → Matrix (ι × Bool) (ι × Bool) (Laurent Δ),
      MatrixMenu C u A ∧
      ∀ n y, ((A n).map φ) *ᵥ coordinates (T.upper 0) (T.lower 0) hq y =
        coordinates (T.upper n) (T.lower n) ((T.moves n).next_nontrivial φ g hq)
          ((T.moves n).kernelMap φ g (T.upper 0) (T.lower 0) (T.upper n) (T.lower n) y) := by
  obtain ⟨A,hA,h⟩ := T.kernel_family φ g hq
  exact ⟨A,fun i j => Menu.of_finite ((Set.finite_singleton (1 : ℂ)).insert 0)
    (fun n _ v => hA n i j v),h⟩

theorem Tower.middle_action (n : ℕ) (y : Cycles (labels φ g)) (x : ι → F)
    (hx : period (T.upper 0) (T.lower 0) (labels φ g) y = (line (labels φ g)).mkQ x) :
    period (T.upper n) (T.lower n) (labels φ (next g (towerWords f n))) ((T.moves n).cycles φ g y) =
    (line (labels φ (next g (towerWords f n)))).mkQ (((longProduct g f n).map φ) *ᵥ x) := by
  rw [(T.moves n).natural φ g (T.upper 0) (T.lower 0) (T.upper n) (T.lower n),hx,longProduct_eq]
  rfl

end IET.Slide

end

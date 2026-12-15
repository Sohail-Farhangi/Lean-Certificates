module

public import NilBohr.HKMProjection

/-!
# Towers of finite order with Lie structure groups

The order drops by exactly one along each arrow. Each arrow identifies
exactly the top group orbits, and the structure groups have an additive
local uniformization by a finite-dimensional real space.
-/

@[expose] public section

namespace NilBohr.HKM

open TopologicalSpace

def LieFiber {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X]
    [Nonempty X] {T : X ≃ₜ X} {d : ℕ} (H : FiniteOrder T d) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Nonempty (LocalChart (FiberGroup H) ι)

inductive LieTower : ∀ {X : Type} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] [Nonempty X] {T : X ≃ₜ X} {d : ℕ}, FiniteOrder T d → Prop
  | base {X : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      {T : X ≃ₜ X} {d : ℕ} {H : FiniteOrder T d}
      (h : LieFiber H) (he : d = 1) : LieTower H
  | step {X Y : Type} [TopologicalSpace X] [CompactSpace X] [MetrizableSpace X] [Nonempty X]
      [TopologicalSpace Y] [CompactSpace Y] [MetrizableSpace Y] [Nonempty Y]
      {T : X ≃ₜ X} {R : Y ≃ₜ Y} {π : X → Y} {d m : ℕ}
      {H : FiniteOrder T d} {J : FiniteOrder R m}
      (P : TopFactor H R π) (h : LieFiber H) (he : m+1 = d) (t : LieTower J) : LieTower H

end NilBohr.HKM

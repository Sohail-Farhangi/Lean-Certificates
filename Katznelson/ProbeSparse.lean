module
public import Katznelson.ProbeUnion
public import Katznelson.ProbeTilt

/-! Two pointwise rarity statements for the smoothed status. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

open Channels
variable {m r W R J A N : ℕ} {q : Axis r m → ℕ}
    {Y : Type} [AddCommGroup Y]
    {u : Y → Grid q} {a : Fin (N^6) → Y}

variable [∀ i, NeZero (q i)] [Fintype Y]

def Sparse (N : ℕ) (r : Grid q → Y → ℝ) :=
  (∀ x (C : Finset Y), (∀ y ∈ C, r x y < 4) → C.card * N ≤ Fintype.card Y) ∧
  ∀ y (C : Finset (Grid q)), (∀ x ∈ C, r x y < 4) → C.card * N ≤ Fintype.card (Grid q)

theorem sparse (hN : 6 ≤ N) (hA : 0 < A) (hJ : 0 < J)
    (hr : Rare (N^(tax (4*J))) (4*A+1) u) : Sparse N (status A J u a) := by
  classical
  constructor
  · intro x C hc
    apply small_union hN (fun y => (x,y)) _ C (fun y hy => active hA hJ (hc y hy))
    intro b B hb
    have hh := hr.1 x (B.map (Equiv.addRight b).toEmbedding) (by
      intro y hy
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hy
      exact hb _ ht)
    rwa [card_map] at hh
  intro y C hc
  exact small_union hN (fun x => (x,y)) (fun b => hr.2 (y+b)) C
    (fun x hx => active hA hJ (hc x hx))

end Katznelson.Probes
end

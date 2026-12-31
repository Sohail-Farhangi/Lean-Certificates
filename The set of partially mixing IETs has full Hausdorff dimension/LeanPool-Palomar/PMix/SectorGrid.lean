module

public import PMix.SectorAxis

/-! # Periods of the induced action on the set of components -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
variable {X Γ L : Type*} {g : Γ → X → X} {d : ℕ} [Field L]

structure Grid (L : Type*) [Field L] (g : Γ → X → X) (d : ℕ) where
  H : Axis L g
  V : Axis L g
  moves : Moves g
  boxes : ∀ a b, Commutes g d (H.shift a) (V.shift b)

def gridOfSmall [LinearOrder L] [IsStrictOrderedRing L] [Archimedean L]
    (H V : Axis L g) (hm : Moves g) {ε : L} (he : 0 < ε)
    (h : ∀ a b, |a| < ε → |b| < ε → Commutes g d (H.shift a) (V.shift b)) : Grid L g d :=
  ⟨H,V,hm,fun a b ↦ H.all_commute he hm (fun s hs ↦
    (V.all_commute he hm (fun t ht ↦ (h s t hs ht).swap) b).swap) a⟩

namespace Grid
variable (B : Grid L g d)

def shift (u : L × L) : Equiv.Perm X := (B.H.shift u.1).trans (B.V.shift u.2)

theorem act (u : L × L) : Acts g (B.shift u) :=
  (B.H.act u.1).trans (B.V.act u.2) B.moves

theorem zero (x : X) : B.shift 0 x = x := by
  change B.V.shift 0 (B.H.shift 0 x) = x
  rw [B.H.zero,B.V.zero]

theorem add (u v : L × L) (x : X) :
    B.shift (u + v) x ∈ cluster (patches g d) (B.shift v (B.shift u x)) := by
  change B.V.shift (u.2 + v.2) (B.H.shift (u.1 + v.1) x) ∈ _
  rw [B.H.add,B.V.add]
  exact (B.V.act v.2).push B.moves (B.boxes v.1 u.2 (B.H.shift u.1 x))

def periods (x : X) : AddSubgroup (L × L) where
  carrier := {v | B.shift v x ∈ cluster (patches g d) x}
  zero_mem' := by
    change B.shift 0 x ∈ cluster (patches g d) x
    rw [B.zero]
    exact root_mem _ _
  add_mem' := by
    intro u v hu hv
    exact chain (chain hv ((B.act v).push B.moves hu)) (B.add u v x)
  neg_mem' := by
    intro v hv
    have h := chain ((B.act (-v)).push B.moves hv) (B.add v (-v) x)
    rw [add_neg_cancel,B.zero] at h
    exact back h

end Grid
end PMix.Sectors

module
public import Katznelson.ListDraw

/-! Combining the simultaneous matching and the conditional stability estimates. Only the first sample needs to avoid the decision walls. -/
@[expose] public section
noncomputable section
namespace Katznelson.Refresh
open Finset Routing Palette Lists
open scoped ENNReal

variable {t : ℕ}

namespace Mesh

variable (M : Mesh t)

def Flexible (g : M.Draw → Axle → Spin) :=
  ∀ s x, ∃ u v, ∀ i, g (Function.update x (Sum.inl s) i) s = Pairing.twist u v (M.f i)

theorem stays {g : M.Draw → Axle → Spin} (h : M.Flexible g) :
    Often (Fintype.card Axle * (2*M.α)) (fun x => ∀ s, Pairing.Safe M.r (g x s)) := by
  apply simultaneous (fun s x => Pairing.Safe M.r (g x s))
  intro s
  apply M.draw_often (Sum.inl s)
  intro x
  obtain ⟨u,v,he⟩ := h s x
  have : Nonempty (Fin M.m) := ⟨⟨0,M.pos⟩⟩
  apply by_count
  intro C hC
  rw [Fintype.card_fin]
  apply Pairing.unstable M.pos M.law (by linarith [M.scale,M.hd]) M.safe u v
  intro i hi
  rw [← he]
  exact hC i hi

def Aligned (u v u' v' : Slot t → Spin) (x y : M.Draw) :=
  ∀ s, dist (M.marks u v x s) (M.marks u' v' y s) < 2*M.δ

theorem all_labels {g g' : M.Draw → Axle → Spin}
    (h : M.Flexible g) {σ : Equiv.Perm M.Draw} {u v u' v' : Slot t → Spin}
    (ha : Often (Fintype.card (Slot t) * (2*M.α)) (fun x => M.Aligned u v u' v' x (σ x)))
    (he : ∀ x y, M.Aligned u v u' v' x y → ∀ s, dist (g x s) (g' y s) < M.r) :
    Often (costAt t M.α) (fun x => ∀ s, label (g x s) = label (g' (σ x) s)) := by
  exact (ha.both (M.stays h)).mono (fun x hx s => hx.2 s _ (he _ _ hx.1 s))

end Mesh

end Katznelson.Refresh
end

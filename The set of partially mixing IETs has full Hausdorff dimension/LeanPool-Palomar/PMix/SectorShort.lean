module

public import PMix.SectorEdges

/-! # Local coordinates and the shortest of the outgoing strips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)


def index (z : X) : Fin (n+1) := (C.full z).choose

def localX (z : X) := (C.read z).1 - B.L (C.index z)

theorem x_pos {i : Fin (n+1)} {x y : ℝ} (hx : x ∈ Ico 0 (B.w i)) (hy : y ∈ Ico 0 (B.r i)) :
    C.localX (C.put (B.L i + x) y) = x := by
  obtain ⟨u,v,hu,hv,he⟩ := (C.full (C.put (B.L i + x) y)).choose_spec
  have ht := congrArg C.read he
  rw [C.onTile _ _ _ hx hy,C.onTile _ _ _ hu hv,Prod.mk.injEq] at ht
  have hi : i = C.index (C.put (B.L i + x) y) := C.disjoint _ _ _ _ hx hu ht.1
  rw [localX,C.onTile _ _ _ hx hy,← hi,add_sub_cancel_left]

end Chart
namespace Board
variable (B : Board e n)

def narrow : Fin n := ⟨n-1, by have := B.many; omega⟩

theorem start_lt : 0 < B.narrow.val := by
  unfold narrow
  have := B.many
  simp only
  omega

theorem next : B.narrow.succ = Fin.last n := by
  ext
  rw [Fin.val_succ,Fin.val_last]
  exact Nat.sub_add_cancel (le_trans (by decide) B.many)

theorem before {i : Fin n} (hi : i ≠ B.narrow) :
    B.w B.narrow.castSucc + (e:ℝ) < B.w i.castSucc := by
  apply B.narrower
  · have he : i.val ≠ n-1 := fun h ↦ hi (Fin.ext h)
    have ht := i.isLt
    change i.val < n-1
    omega
  exact B.narrow.isLt

end Board
end PMix.Sectors

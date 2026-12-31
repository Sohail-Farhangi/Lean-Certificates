module

public import PMix.SectorPassage
public import PMix.SectorChart

/-! # A region at any point that can be moved near a corner -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g} {S : Slits H V e n}


theorem Slits.in_component (P : Passage S) (hm : Moves g)
    {a : X} (hi : (cluster (patches g n) a).Infinite)
    {f : Equiv.Perm X} (hf : Acts g f)
    (x : Corner e) (i : Fin n) (he : f a = S.corner x i) :
    HasRegion g a := by
  have hs : S.corner x P.target ∈ cluster (patches g n) (f a) :=
    step (S.corners.patch hm x) ⟨i,he.symm⟩ (mem_range_self _)
  have hh := hf.symm.push hm hs
  rw [Equiv.symm_apply_apply] at hh
  exact (hf.symm.crossing hm (P.seed hm x)).region hh hi

def plane (K : Subfield ℝ) : K × K →+ ℝ × ℝ :=
  { toFun := fun x ↦ (x.1.val,x.2.val)
    map_zero' := rfl
    map_add' := fun _ _ ↦ rfl }

structure Access (S : Slits H V e n) (z : X) : Prop where
  near : ∃ (a b : K) (x : Corner e), H.shift a (V.shift b z) = S.corner x 0
  localHeight : ∃ (read : X → ℝ) (ε : ℝ), 0 < ε ∧ ∀ u : K × K, ‖plane K u‖ < ε →
    read (V.shift u.2 (H.shift u.1 z)) - read z = (u.2:ℝ)
  trips : ∃ v : Fin (n+1) → K × K,
    Function.Injective (fun c : Fin (n+1) → ℤ ↦ (plane K (∑ i, c i • v i)).2) ∧
    ∀ i, ∃ u w : K,
      H.shift (v i).1 (V.shift (v i).2 (H.shift w (V.shift u z))) =
      H.shift w (V.shift u z)

theorem Access.region (P : Passage S) (hm : Moves g) (hn : 2 < n+1)
    {z : X} (h : Access S z) : HasRegion g z := by
  obtain ⟨a,b,x,he⟩ := h.near
  refine Slits.in_component P hm ?_ ((V.act b).trans (H.act a) hm) x 0 he
  let B := S.corners.grid hm
  obtain ⟨v,hv,ht⟩ := h.trips
  obtain ⟨read,ε,hε,hr⟩ := h.localHeight
  refine B.infinite hn z (plane K) v ?_ hv read hε hr
  intro i
  obtain ⟨u,w,hw⟩ := ht i
  exact B.base u w hw

end PMix.Sectors

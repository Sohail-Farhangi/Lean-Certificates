module

public import PMix.SectorBaseCorner
public import PMix.SectorBridge

/-! # The actual period vectors witnessed by return trips -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}




namespace Board
variable (B : Board e n)

def period (i : Fin (n+1)) : K × K :=
  (⟨B.L i - B.R i,K.sub_mem (B.kL i) (B.kR i)⟩,⟨B.r i,B.kr i⟩)

theorem independent : Function.Injective (fun c : Fin (n+1) → ℤ ↦
    (plane K (∑ i, c i • B.period i)).2) := by
  intro c d hd
  simp only [map_sum,map_zsmul,Prod.snd_sum] at hd
  exact B.indep hd

end Board
namespace Chart
variable {B : Board e n} (C : Chart B H V)

theorem near (z : X) :
    ∃ (a b : K) (x : Corner e), H.shift a (V.shift b z) = C.slits.corner x 0 := by
  obtain ⟨a,b,x,y,hx,hy,he⟩ := C.base_corner z 0
  refine ⟨a,b,(⟨x,hx⟩,⟨y,hy⟩),?_⟩
  change _ = B.left C.put 0 x y
  rw [he,Board.left,Fin.castSucc_zero,Fin.val_zero,B.vert.zero,zero_add]

include C in
theorem trip (z : X) (i : Fin (n+1)) :
    ∃ u w : K,
      H.shift (B.period i).1 (V.shift (B.period i).2 (H.shift w (V.shift u z))) =
      H.shift w (V.shift u z) := by
  obtain ⟨a,b,x,y,hx,hy,he⟩ := C.base_corner z i
  have hw := B.short hx i
  have hh : B.R i + x + ((B.period i).1:ℝ) = B.L i + x := by
    change B.R i + x + (B.L i - B.R i) = _
    ring
  have hb : B.R i + x + ((B.period i).1:ℝ) ∈ Ico 0 B.W := hh.symm ▸ B.inside hw
  refine ⟨b,a,?_⟩
  rw [he,C.up _ (B.inside hw),add_comm y]
  change H.shift _ (C.put _ (B.r i + y)) = _
  rw [C.over _ _ hw,C.flat _ _ _ (B.right_inside hw) hb (Board.band_base hy),hh]

end Chart
end PMix.Sectors

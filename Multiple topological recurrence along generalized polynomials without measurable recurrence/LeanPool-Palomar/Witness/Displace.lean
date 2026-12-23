module
public import Witness.Cross
/-! At good columns, the long move agrees on all old observations
with the flip composed with one of the three short moves. -/
@[expose] public section
noncomputable section
namespace Witness.Tower

def Offsets.error (e : Offsets) (i d : ℕ) : ZZ :=
  Multiplicative.ofAdd ((e.e (i+d) : ℤ) - e.e i)

theorem Offsets.error_small (e : Offsets) (i d : ℕ) :
    -1 ≤ (e.error i d).toAdd ∧ (e.error i d).toAdd ≤ 1 := by
  have := e.small i
  have := e.small (i+d)
  change -1 ≤ (e.e (i+d) : ℤ) - e.e i ∧ (e.e (i+d) : ℤ) - e.e i ≤ 1
  omega

namespace Plan
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)
theorem flip_view (j : ℕ) (p : Point X) :
    B.view T j (swap p) = ((B.view T j p).1,(B.view T j p).2 + 1) := by
  simp only [view,swap]
  congr 1
  abel

theorem compare {j k d : ℕ} {p : Point X} (hk : k ≤ j)
    (hp : B.regular p.1) (hs : p.1 ∈ B.core 2 j) (hg : p.1 ∈ C.good T j)
    (hd : d ∈ (T j).moves) :
    B.obs k (advance (B.system T) (C.P j*d) p) =
      B.obs k (swap ((B.system T).act ((B.E j).error (C.digit j p.1) d) p)) := by
  change 2 ≤ B.level j p.1 ∧ B.level j p.1 + 2 + 1 < C.P j at hs
  obtain ⟨hi,hf,_⟩ := (T j).copies_flip (i := C.digit j p.1) (r := C.radix j) hg hd
  let t := (B.E j).error (C.digit j p.1) d
  have he := (B.E j).error_small (C.digit j p.1) d
  change -1 ≤ t.toAdd ∧ t.toAdd ≤ 1 at he
  let b := ((B.level j p.1 : ℤ) + t.toAdd).toNat
  have heq : (b : ℤ) = B.level j p.1 + t.toAdd := Int.toNat_of_nonneg (by omega)
  have hb : b+1 < C.P j := by omega
  have ha : B.level j p.1+1 < C.P j := by omega
  have hw := B.within T hp ha hb heq

  have he' : t.toAdd = ((B.E j).e (C.digit j p.1+d) : ℤ) - (B.E j).e (C.digit j p.1) := rfl
  have hv := B.offset T (n := C.P j*d) hp ha hb hi rfl (by omega)
  apply B.sees T hk
  rw [hv,hf,add_sub_cancel_left,B.flip_view,hw]

theorem safe_zero {n : ZZ} {p : Point X}
    (hp : B.regular p.1) (hs : ∀ j, p.1 ∈ B.core 2 j)
    (he : -1 ≤ n.toAdd ∧ n.toAdd ≤ 1) :
    ((B.system T).act n p).2 = p.2 := by
  have hs0 : 2 ≤ B.level 0 p.1 ∧ B.level 0 p.1 + 2 + 1 < C.P 0 := hs 0
  have h := local_motion (n := n) (j := 0) hp (by omega) (by omega) (by omega)
  change B.coc T n p.1 + p.2 = p.2
  rw [B.coc_of_eventually T (B.stabilized T h.2)]
  simp [delta,Clock.label]

theorem avoid_point {p : Point X} (hr : B.regular p.1) (hs : ∀ j, p.1 ∈ B.core 2 j)
    (hg : ∀ j, p.1 ∈ C.good T j) {n : ℕ} (hn : n ∈ along T C.P) :
    (advance (B.system T) n p).2 = 1 + p.2 := by
  obtain ⟨j,d,hd,rfl⟩ := hn
  have h := congrArg Prod.snd (B.compare T (p := p) (Nat.zero_le j) hr (hs j) (hg j) hd)
  exact h.trans (congrArg (1+·) (B.safe_zero T (p := p) hr hs
    ((B.E j).error_small (C.digit j p.1) d)))

end Plan
end Witness.Tower

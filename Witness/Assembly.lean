module
public import Witness.Requests

/-! One infinite set, with the dilation at each stage chosen independently. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Finset

structure Tile where
  len : ℕ
  bound : 2 ≤ len
  moves : Set ℕ
  small : ∀ h ∈ moves, 0 < h ∧ h < len
  bit : ℕ → ZMod 2
  good : Finset ℕ
  inside : good ⊆ range len
  flip : ∀ i ∈ good, ∀ h ∈ moves, i+h < len ∧ bit (i+h) = bit i + 1

def Accurate (T : Tile) (ε : ℝ) : Prop :=
  (1-ε) * T.len < (T.good.card : ℝ)

def HasTiles : Prop :=
  ∀ R : Request, ∀ ε : ℝ, 0 < ε → ∃ T : Tile, Accurate T ε ∧ Gives T.moves R

def along (T : ℕ → Tile) (P : ℕ → ℕ) : Set ℕ :=
  {n | ∃ j h, h ∈ (T j).moves ∧ n = P j * h}

structure Recurring (S : Set ℕ) : Prop where
  times : UnboundedTimes S
  colors : ColorReturns S
  opens : OpenReturns S

theorem assemble (tiles : HasTiles) (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ T : ℕ → Tile, (∀ j, Accurate (T j) (ε j)) ∧
      ∀ P : ℕ → ℕ, (∀ j, 0 < P j) → Tendsto P atTop atTop → Recurring (along T P) := by
  let _ : Nonempty Request := ⟨⟨0,fun _ => .zero,0,0⟩⟩
  obtain ⟨e,hs⟩ := schedule (α := Request)
  choose T ht hT using fun j => tiles (e j) (ε j) (he j)
  refine ⟨T,ht,?_⟩
  intro P hp hlim
  have colors : ColorReturns (along T P) := by
    intro k q hq r c B
    obtain ⟨R,hR⟩ := one_request q hq r
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hlim.eventually (eventually_gt_atTop B))
    obtain ⟨j,hj,ej⟩ := hs R N
    have hg := hT j
    rw [ej] at hg
    obtain ⟨h,hh,hpos,y,hy⟩ := hR _ hg (P j) c
    exact ⟨_,⟨j,h,hh,rfl⟩,lt_of_lt_of_le (hN j hj.le)
      (Nat.le_mul_of_pos_right _ hpos),y,hy⟩
  refine ⟨⟨?_,?_⟩,colors,colors.openReturns⟩
  · rintro ⟨j,h,hh,e⟩
    exact (Nat.mul_pos (hp j) ((T j).small h hh).1).ne e
  · intro B
    obtain ⟨n,hn,hB,_⟩ := colors (k := 1) (fun _ => id) (fun _ => .var)
      (fun _ => (0 : Fin 1)) B
    exact ⟨n,hn,hB⟩

end Witness

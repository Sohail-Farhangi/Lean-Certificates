module
public import Witness.Tile
/-! The complete finite block theorem and the positive part of Theorem A. -/
@[expose] public section
noncomputable section
namespace Witness
open Finset Filter

theorem finite_tiles : HasTiles := by
  rintro ⟨k,u,r,m⟩ ε he
  obtain ⟨δ,hd,hh⟩ := cube ε he
  obtain ⟨l,hl⟩ := rich_masks
  obtain ⟨N,hN⟩ := finite_bound mask_graphs hl full hd
    (show 0 < 1/(m+1 : ℝ) by positivity) u r
  obtain ⟨h,G,hg,hw⟩ := hh l N
  obtain ⟨A,ha,hb⟩ := large_base N hg
  have hw' : Works l δ N G := hw
  refine ⟨tile ha hw',?_,?_⟩
  · unfold Accurate
    rw [tile_count]
    change (1-ε) * (↑((base A N)^width h) : ℝ) < _
    simpa only [Nat.cast_mul,Nat.cast_pow] using hb
  · intro P f hf c
    let a := fun i => ((P * pack (base A N) (digit l i : Cell h → ℕ) : ℕ) : ℤ)
    obtain ⟨E,hs,hr,y,hy⟩ := hN a f hf c
    have hh : total a E = ((P * moveBy A N h l E : ℕ) : ℤ) := by
      have heq : moveBy A N h l E = ∑ i ∈ E, pack (base A N) (digit l i : Cell h → ℕ) :=
        pack_sum (fun i => (digit l i : Cell h → ℕ)) E
      rw [heq,mul_sum,Nat.cast_sum]
      rfl
    rw [hh] at hy
    exact ⟨_,⟨E,⟨hs,hr⟩,rfl⟩,move_pos _ _ ha hr.1,y,hy⟩

/-- All four constructions may prescribe their dilations *after* seeing every tile. -/
theorem positive (ε : ℕ → ℝ) (he : ∀ j, 0 < ε j) :
    ∃ T : ℕ → Tile, (∀ j, Accurate (T j) (ε j)) ∧
      ∀ P : ℕ → ℕ, (∀ j, 0 < P j) → Tendsto P atTop atTop → Recurring (along T P) :=
  assemble finite_tiles ε he
end Witness

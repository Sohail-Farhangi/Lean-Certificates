module
public import Witness.Thinning

@[expose] public section
noncomputable section
namespace Witness
open Filter Finset
variable {L : Type} [AddCommGroup L] {g : Gauge L} {l : ℕ → L}

@[simp]
theorem regroup_id (l : ℕ → L) : regroup Blocks.id l = l := by
  funext i
  change lab l {i} = _
  simp [lab]

theorem regroup_comp (b c : Blocks) (l : ℕ → L) :
    regroup (b.comp c) l = regroup c (regroup b l) := by
  funext i
  exact (regroup_lab b l (c {i})).symm

theorem Rich.comp {b c : Blocks} (h : Rich g (regroup c (regroup b l))) :
    Rich g (regroup (b.comp c) l) := by rwa [regroup_comp]

namespace Poly
variable {p q : MapB (Far ℝ)}
theorem zero : Poly (fun _ => 0) := ⟨rfl,0,Deg.const _⟩
theorem restrict (hp : Poly p) (b : Blocks) : Poly (fun E => p (b E)) := by
  obtain ⟨hz,d,hd⟩ := hp
  exact ⟨by simp [b.empty,hz],d,hd.restrict b⟩
theorem add (hp : Poly p) (hq : Poly q) : Poly (fun E => p E + q E) := by
  obtain ⟨hz,d,hd⟩ := hp
  obtain ⟨hz',e,he⟩ := hq
  exact ⟨by simp [hz,hz'],max d e,(hd.mono (le_max_left _ _)).add (he.mono (le_max_right _ _))⟩
theorem mul (hp : Poly p) (hq : Poly q) : Poly (fun E => p E * q E) := by
  obtain ⟨hz,d,hd⟩ := hp
  obtain ⟨hz',e,he⟩ := hq
  exact ⟨by simp [hz],d+e,hd.mul he⟩
theorem scale (hp : Poly p) (a : Far ℝ) : Poly (fun E => a * p E) := by
  obtain ⟨hz,d,hd⟩ := hp
  exact ⟨by simp [hz],0+d,(Deg.const a).mul hd⟩
end Poly
end Witness

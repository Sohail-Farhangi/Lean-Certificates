module
public import Revision.DGData

/-! Use the random screen to generate heights, then compress the large vectors only. -/
@[expose] public section
noncomputable section
namespace Katznelson.DualGraph
open Finset
open Set TopologicalSpace Filter Topology Function
open FiniteRotation Spin


variable {M s P m C D K L : ℕ} {ρ ν : ℝ}
open Rows
theorem engine (H : Rows 2 M s) (z : H.Seed P)
    (F : Reducer (Output P) m ρ) (hs : s = F.s)
    (hρ : 0 < ρ) (hν : 0 < ν) (hL : 0 < L) (hC : 0 < C)
    (h₁ : 16*(C:ℝ) ≤ ρ*L) (h₂ : 16*(C:ℝ) ≤ F.tol*L)
    (hg : H.Atlas64 z (D+K+C) (2*L+16*C*K+16*C) (ν/C)) :
    Nonempty (Data H.Station (RunBy H C) m D K ρ ν) := by
  obtain ⟨g,hg⟩ := hg
  have hp : 0 < (L:ℝ) := by positivity
  refine ⟨⟨thin H z C D L,fun h d => thin_step h d,fun h d => thin_back h d,
    g 0,?_,fun x t => emit L ‖H.raw64 z x t‖,fun _ _ => emit_bound ..,?_,?_,
    fun x t => F.g (H.raw64 z x t),?_⟩⟩
  · rintro x y e b u ⟨_,l,hl,h⟩ ⟨t,ht,hw⟩ hu
    have he : (l:ℝ) ≤ C := by exact_mod_cast hl
    have hu' : (u:ℝ) ≤ K := by exact_mod_cast hu
    apply (h.height z hg (t := t) (by omega) ?_).trans
    · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
      nlinarith
    push_cast
    linarith [mul_le_mul_of_nonneg_left hu' (show (0:ℝ) ≤ 16*C by positivity)]
  · intro x hx t ht
    apply emit_full hp
    by_contra! hr
    exact hx ⟨t,by simpa using ht,by simpa using hr.le⟩
  · rintro x y e b ⟨_,l,hl,h⟩ t
    apply emit_change hp hρ
    exact (h.size z t).trans ((mul_le_mul_of_nonneg_left
      (show (l:ℝ) ≤ C by exact_mod_cast hl) (by norm_num : (0:ℝ) ≤ 16)).trans h₁)
  · rintro x y e b ⟨_,l,hl,h⟩ t hx hy
    have ha := emit_pos hp hx
    have hb := emit_pos hp hy
    apply le_of_lt
    refine F.ok b _ _ (norm_pos_iff.mp (hp.trans ha)) (norm_pos_iff.mp (hp.trans hb)) ?_
    intro i
    rw [← hs]
    refine (h.raw z t i).trans ?_
    have he : (l:ℝ) ≤ C := by exact_mod_cast hl
    linarith [mul_le_mul_of_nonneg_left ha.le F.pos.le]

end Katznelson.DualGraph
end

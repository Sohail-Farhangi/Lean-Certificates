module

public import PCoeff.WingDecode

/-! # Decomposing an ordinary piece into preparation and test words -/
@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology ENNReal
namespace PMix.Fixed

namespace Thread
open PMix.Tree PMix.Window Radial Radial.Plant LocalTest PMix.Rauzy PMix.Marker
open Return Suspend Tape Pressure Deck Peak PMix.Wedge
open Real (exp)
variable {k : ℕ} {π : Equiv.Perm (Fin k)} {S : Shining π} {K L T ρ : ℝ} {n : ℕ}

namespace Wings
variable (W : Wings S K L T n) {Y : ℤ → Box S} {s i : ℤ} {m j : ℕ}

open Matrix
open scoped Matrix
variable {v : Row S.base.dim}

variable {H : ℕ → Row S.base.dim} {o b e d a l : ℕ} {t B η : ℝ}

theorem two_pieces (h : W.Joined Y) (ho : Ordinary s (d+m)) (hn : W.N ≤ d+m) :
    ∃ u w : List W.alphabet, u.length = d ∧ w.length = m ∧
      clip Y s d = u.map W.item ∧ clip Y (s+d) m = w.map W.item ∧
      ¬ W.test.bad (d+m) (u++w) := by
  obtain ⟨b,ω,hω,r,hr⟩ := W.outside h ho
  let l := readWord b (Window.segment ω r (d+m))
  have hl : l.length = d+m := by unfold l; rw [read_length,seg_len]
  have hu : (l.take d).length = d := by rw [List.length_take,hl,Nat.min_eq_left (by omega)]
  have he : clip Y s (d+m) = l.map W.item := hr
  rw [clip_add,← List.take_append_drop d l,List.map_append] at he
  obtain ⟨h₁,h₂⟩ := List.append_inj he (by rw [clip_len,List.length_map,hu])
  refine ⟨l.take d,l.drop d,hu,by rw [List.length_drop,hl]; omega,h₁,h₂,?_⟩
  rw [List.take_append_drop]
  exact (W.clear b ω hω _ hn r).1.1

end Wings

end Thread

end PMix.Fixed

module
public import Katznelson.CutPrint

/-! The common-lag rule requires no graph move, only a low-digit change away from the exceptional cuts. -/
@[expose] public section
noncomputable section
namespace Katznelson.Limit
open Set Filter Topology TopologicalSpace MeasureTheory
open Palette Reading
open scoped Tower.Chain ENNReal

structure Clean (C : Canvas) (a b : ℤ) (i M : ℕ) : Prop where
  reach : i < (C.cut a).n
  setup : C.cut b = C.cut a
  gates : (C.view b).gate = (C.view a).gate
  high : (C.view b).P = (C.view a).P
  bad : (C.view b).bad = (C.view a).bad
  gauge : C.carry b = C.carry a
  low : ∀ t < (C.cut a).n, (C.view b).w t = (C.view a).w t + if t = i then (M:ℤ) else 0

theorem Clean.result {C : Canvas} {a b : ℤ} {i M : ℕ} (h : Clean C a b i M)
    (hm : (M : ZMod 5) = 1) :
    C.J a = C.J b ∧ C.Z b - C.Z a = value (C.cut a) (C.view a) i := by
  constructor
  · unfold Canvas.J
    rw [h.setup,h.gauge]
    refine Prod.ext rfl ?_
    change aux _ _ = aux _ _
    unfold aux G row W Palette.C cell
    rw [h.gates,h.high]
  unfold Canvas.Z
  rw [h.setup]
  apply single_value h.reach (choice_same fun t _ => congrFun h.bad t)
  intro t ht
  rw [h.low _ ht]
  by_cases he : t = i
  · simp [spike,he,hm]
  simp [spike,he]

variable {V : ℕ → ℕ}

structure Scans (P : ℕ → Print V) (D : Archive) (L : ℕ → ℕ) where
  M : ℕ → ℕ
  lo : ℕ → ℤ
  hi : ℕ → ℤ
  rare : Tendsto (fun i => (M i : ℝ≥0∞) / V i) atTop (𝓝 0)
  one : ∀ i, (M i : ZMod 5) = 1
  free : ∀ i, ∀ᶠ n in atTop, ∀ t : ℤ,
    let c := (P n).pic
    let w := (c.view t).w i
    w + M i < V i → Carry.lowTag (V i) (lo i) (hi i) (w + M i) =
      Carry.lowTag (V i) (lo i) (hi i) w →
    (c.cut t).k i = D.question i ∧ Clean c t (t+L i) i (M i)

def Scans.schedule {P : ℕ → Print V} {D : Archive} {L : ℕ → ℕ} (s : Scans P D L) :
    Schedule D L (display P) where
  M := s.M
  lo := s.lo
  hi := s.hi
  rare := s.rare
  inspect := by
    intro i
    filter_upwards [s.free i] with n hn
    intro t
    dsimp only
    rw [digit_print]
    intro ht he
    obtain ⟨hk,h⟩ := hn t ht he
    obtain ⟨ha,hb⟩ := h.result (s.one i)
    rw [value,hk] at hb
    simp only [paint,display,Print.stream,move,System.shift,zero_add,add_comm (L i : ℤ) t,
      answer]
    exact ⟨ha,hb⟩

end Katznelson.Limit
end

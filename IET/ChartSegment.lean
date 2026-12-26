module
public import IET.ChartMinimal

/-! # Concatenating original-clock return segments over a smaller interval -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open Return

namespace Base
variable (B C : Base)

def sub : Base where
  u := B.coord C.u
  a := B.a*C.a
  pos := mul_pos B.pos C.pos
  lo := add_nonneg B.lo (mul_nonneg B.pos.le C.lo)
  hi := by
    unfold coord
    nlinarith [B.hi, mul_le_mul_of_nonneg_left C.hi B.pos.le]

theorem coord_sub (z : ℝ) : (B.sub C).coord z = B.coord (C.coord z) := by
  unfold coord sub
  dsimp [coord]
  ring

theorem sub_le : (B.sub C).J ⊆ B.J := by
  apply Ioo_subset_Ioo
  · exact le_add_of_nonneg_right (mul_nonneg B.pos.le C.lo)
  change B.u + B.a*C.u + B.a*C.a ≤ B.u + B.a
  nlinarith [mul_le_mul_of_nonneg_left C.hi B.pos.le]

theorem mem_sub {z : ℝ} : B.coord z ∈ (B.sub C).J ↔ z ∈ C.J := by
  change B.u+B.a*z ∈ Ioo (B.u+B.a*C.u) (B.u+B.a*C.u+B.a*C.a) ↔ _
  rw [show B.u+B.a*C.u+B.a*C.a = B.u+B.a*(C.u+C.a) by ring]
  simp [J,B.pos]

end Base

variable {T : ℝ → ℝ} {B C : Base} {s : Set ℝ} {k m : ℕ} {u v w : ℝ}

/-- The offset is in the unit coordinates of B. A segment is allowed
to start or end outside the smaller base, but cannot hit it in between. -/
structure Segment (T : ℝ → ℝ) (B C : Base) (s : Set ℝ) (u v : ℝ) (k : ℕ) : Prop where
  pos : ∀ z ∈ s, 0 < k
  reg : ∀ z ∈ s, ∀ j < k, Regular 0 1 T (T^[j] (B.coord (C.coord z + u)))
  skip : ∀ z ∈ s, ∀ j, 0 < j → j < k →
    T^[j] (B.coord (C.coord z + u)) ∉ (B.sub C).J
  level : ∀ j ≤ k, ∃ d : ℝ, ∀ z ∈ s,
    T^[j] (B.coord (C.coord z + u)) = B.coord (C.coord z + u) + d
  endpt : ∀ z ∈ s, T^[k] (B.coord (C.coord z + u)) = B.coord (C.coord z + v)

theorem Branch.segment {s₀ : Set ℝ} {d : ℝ} (h : Branch T B s₀ k d)
    (hsub : ∀ z ∈ s, C.coord z + u ∈ s₀) :
    Segment T B C s u (u+d) k := by
  constructor
  · exact fun z hz => (h.first _ (hsub z hz)).pos
  · exact fun z hz => (h.first _ (hsub z hz)).reg
  · exact fun z hz j hj he hh =>
      (h.first _ (hsub z hz)).avoids j hj he (B.sub_le C hh)
  · intro j hj
    obtain ⟨c,hc⟩ := h.level j hj
    exact ⟨c,fun z hz => hc _ (hsub z hz)⟩
  intro z hz
  rw [h.shift _ (hsub z hz), add_assoc]

theorem Segment.join (h : Segment T B C s u v k) (g : Segment T B C s v w m)
    (hm : ∀ z ∈ s, C.coord z + v ∉ C.J) : Segment T B C s u w (k+m) := by
  constructor
  · exact fun z hz => (h.pos z hz).trans_le (Nat.le_add_right _ _)
  · intro z hz j hj
    rcases lt_or_ge j k with hj'|hj'
    · exact h.reg _ hz j hj'
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj'
    rw [Nat.add_comm k i, Function.iterate_add_apply, h.endpt z hz]
    exact g.reg _ hz i (by omega)
  · intro z hz j hj hj'
    rcases lt_trichotomy j k with hl|rfl|hg
    · exact h.skip _ hz j hj hl
    · rw [h.endpt z hz,B.mem_sub]
      exact hm _ hz
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hg.le
    rw [Nat.add_comm k i, Function.iterate_add_apply, h.endpt z hz]
    exact g.skip _ hz i (by omega) (by omega)
  · intro j hj
    rcases le_total j k with he|he
    · exact h.level j he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨d,hd⟩ := g.level i (by omega)
    obtain ⟨c,hc⟩ := h.level k le_rfl
    refine ⟨c+d,?_⟩
    intro z hz
    rw [Nat.add_comm k i,Function.iterate_add_apply, h.endpt z hz,hd z hz,
      ← h.endpt z hz,hc z hz,add_assoc]
  intro z hz
  rw [Nat.add_comm k m, Function.iterate_add_apply, h.endpt z hz, g.endpt z hz]

theorem Segment.close (h : Segment T B C s 0 v k)
    (hs : s ⊆ Ioo (0 : ℝ) 1) (he : ∀ z ∈ s, C.coord z + v ∈ C.J) :
    Branch T (B.sub C) s k (v / C.a) := by
  constructor
  · intro z hz
    have hb : C.coord z ∈ C.J := by
      have hz' := hs hz
      unfold Base.coord Base.J
      exact ⟨lt_add_of_pos_right _ (mul_pos C.pos hz'.1),
        add_lt_add_right (mul_lt_of_lt_one_right C.pos hz'.2) _⟩
    rw [B.coord_sub, ← add_zero (C.coord z)]
    refine ⟨⟨?_,h.reg z hz,h.skip z hz⟩, h.pos z hz, ?_⟩
    · rw [B.mem_sub,add_zero]
      exact hb
    rw [h.endpt z hz,B.mem_sub]
    exact he z hz
  · intro j hj
    simpa only [Base.coord_sub, add_zero] using h.level j hj
  intro z hz
  rw [B.coord_sub, B.coord_sub, ← add_zero (C.coord z), h.endpt z hz]
  congr 1
  unfold Base.coord
  field_simp [C.pos.ne']
  ring

end
end IET.Chart

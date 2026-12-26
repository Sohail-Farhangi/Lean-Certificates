module
public import IET.ChartEnds

/-! # No equal end lengths in a minimal chart -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section
open scoped Classical
variable {T : ℝ → ℝ} {ι : Type} [Fintype ι] {L : Layout ι} {r : ι → ℝ}

variable {left : Bool}

theorem Minimal.no_tie (h : Minimal T L r) (hc : 2 ≤ Fintype.card ι)
    (hs : ∀ i, L.w i < 1) {a b : ι}
    (hx : Ends left (L.x a) (L.w a)) (hy : Ends left (L.y b) (L.w b)) :
    L.w a ≠ L.w b := by
  intro he
  have hxy := hx.eq hy he
  have hab : a ≠ b := by
    rintro rfl
    exact h.no_fixed hc _ hxy
  let C := trim left (L.w a) (L.pos a) (hs a)
  let K := {i : ι // i ≠ a}
  let g (i : K) := Equiv.swap a b i.val
  have hg (i : K) : g i ≠ b := by
    intro he'
    exact i.property ((Equiv.swap a b).injective (he'.trans (Equiv.swap_apply_left a b).symm))
  have ht : Row C (fun i : K => L.w i.val) (fun i : K => L.x i.val) :=
    ⟨fun i => hx.remains (L.pos a) (hs a) (L.pos i.val) (L.domain _) (L.disjoint i.property),
      fun _ _ hne => L.disjoint fun he => hne (Subtype.ext he)⟩
  have hbot : Row C (fun i : K => L.w i.val) (fun i : K => L.y (g i)) := by
    have heq : (fun i : K => L.w i.val) = fun i => L.w (g i) :=
      funext fun i => (swap_width L he i.val).symm
    rw [heq]
    have heC : C = trim left (L.w b) (L.pos b) (hs b) := by unfold C; simp [trim,he]
    rw [heC]
    exact ⟨fun i => hy.remains (L.pos b) (hs b) (L.pos _) (L.target _) (L.disjoint_image (hg i)),
      fun _ _ hne => L.disjoint_image fun e => hne (Subtype.ext ((Equiv.swap a b).injective e))⟩
  let Q : Raw C K := ⟨_,_,_,fun i => L.pos i.val,L.complement a,ht,hbot⟩
  apply (card_lt a).not_ge
  apply Q.compare h
  intro i
  by_cases hi : i.val = b
  · have hg' : g i = a := by unfold g; rw [hi,Equiv.swap_apply_right]
    have h₁ (z : ℝ) (hz : z ∈ Q.layout.openCell i) : C.coord z ∈ L.openCell b := by
      have hz' : C.coord z ∈ L.openCell i.val := Q.mem hz
      rwa [hi] at hz'
    have h₂ (z : ℝ) (hz : z ∈ Q.layout.openCell i) :
        C.coord z + L.shift b ∈ L.openCell a := by
      have hh := h₁ z hz
      unfold Layout.shift
      exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
    refine ⟨[b,a],Walk.cons ?_ ?_ (Walk.single ?_),?_⟩
    · simpa only [add_zero] using h₁
    · intro z hz
      rw [zero_add]
      exact hx.miss (L.pos a) (hs a) (h₂ z hz)
    · simpa only [zero_add] using h₂
    rw [Q.shift]
    change cost L.shift [b,a] = L.y (g i) - L.x i.val
    rw [hg',hi]
    simp only [cost_cons,cost_nil,Layout.shift]
    linarith
  have hge : g i = i.val := Equiv.swap_apply_of_ne_of_ne i.property hi
  exact ⟨[i.val], Q.single i.val rfl (show L.y i.val = L.y (g i) by rw [hge]) le_rfl⟩

end
end IET.Chart

module
public import Katznelson.Frames

@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset Classical

variable {n M s N J U P R : ℕ}

theorem quantize (hm : 0 < M) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    ∃ a : Digit M, |x - luminance a| ≤ 1/M ∧ (x = 1 → luminance a = 1) := by
  have hp : 0 < (M:ℝ) := by positivity
  have ht := Nat.floor_le (mul_nonneg hx.1 hp.le)
  have hu := Nat.lt_floor_add_one (x*M)
  have hv : ⌊x*M⌋₊ ≤ M := by
    exact_mod_cast (ht.trans (mul_le_of_le_one_left hp.le hx.2))
  refine ⟨⟨_,Nat.lt_succ_of_le hv⟩,?_,?_⟩
  · simp only [luminance, abs_le]
    constructor
    · have := (div_le_iff₀ hp).mpr ht
      linarith [one_div_pos.mpr hp]
    field_simp
    linarith
  intro he
  subst x
  simp [luminance, hp.ne']

def allowance (M t : ℕ) : ℝ := 1/M + t * grain M

theorem allowance_succ (M t : ℕ) :
    allowance M (t+1) = allowance M t + grain M := by
  unfold allowance
  push_cast
  ring

theorem allowance_low (M t : ℕ) : 1/(M:ℝ) ≤ allowance M t := by
  unfold allowance grain
  exact le_add_of_nonneg_right (by positivity)

theorem allowance_high (hm : 0 < M) {t : ℕ} (ht : t ≤ M) :
    allowance M t ≤ 2/M := by
  have hp : 0 < (M:ℝ) := by positivity
  unfold allowance grain
  have he : (t:ℝ) ≤ M := by exact_mod_cast ht
  calc
    _ ≤ 1/(M:ℝ) + (M:ℝ) * (1/M/M) := by gcongr
    _ = 2/(M:ℝ) := by field_simp; ring

variable (H : Rows n M s)

def Tracks (b : Bool) (x : H.Frame) (v : H.V) (w : Fin M → Digit M) (t : ℕ) :=
  ∀ l, Coupled (x.v b l) (v l) (x.w b l) (luminance (w l)) (allowance M t)

theorem tracked_signal (hm : 0 < M) {b : Bool} {x : H.Frame} {v : H.V}
    {w : Fin M → Digit M} {t : ℕ} (h : H.Tracks b x v w t) (ht : t ≤ M)
    (z : H.Seed P) (i : Fin n) (d : Fin n → ℤ) (q : Fin P) :
    ‖H.osc z i x d (q,b) - H.signal z i v (fun l => luminance (w l)) d q‖ ≤ 16 := by
  simp only [osc,signal,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g := fun _ => (2/(M:ℝ)) * 8) (fun l _ => ?_)).trans
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hp : 0 < (M:ℝ) := by positivity
    field_simp
    norm_num
  apply ((h l).mono (allowance_high hm ht)).scaled (x.bounds b l).1 (by unfold luminance; positivity)
    _ _ (H.colour_le ..) (H.colour_le ..)
  intro he
  obtain ⟨he₁,he₂⟩ := H.stable i _ _ d l he
  rw [colour,colour,he₁,he₂]

def adjust (a : H.Letter) (r : Digit M) (w : Fin M → Digit M) (l : Fin M) :=
  if l ∈ H.mark a then r else w l

theorem track_side (hm : 0 < M) {x y : H.Frame} (h : H.Side x y)
    {b : Bool} {v : H.V} {w : Fin M → Digit M} {t : ℕ}
    (hv : H.Tracks b x v w t) (i : Fin n) :
    ∃ (a : H.Letter) (r : Digit M), 0 = H.change i a ∧
      H.Tracks b y (v + H.motion a) (H.adjust a r w) (t+1) := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨r,hr,_⟩ := quantize hm _ (y.bounds b l)
  refine ⟨.inr ⟨l,y.v b l - v l⟩,r,rfl,fun j => ?_⟩
  by_cases he : j = l
  · subst j
    simp only [Pi.add_apply,motion,Pi.single_eq_same,add_sub_cancel,adjust,mark,mem_singleton,
      ↓reduceIte]
    exact ⟨hr.trans (allowance_low _ _),fun h' => (h' rfl).elim⟩
  have hh := (hl b j he).symm.trans (hv j)
  simpa [adjust,mark,he,motion,Pi.single_eq_of_ne he,allowance_succ,add_comm (grain M)] using hh

end Katznelson.FiniteRotation.Rows
end

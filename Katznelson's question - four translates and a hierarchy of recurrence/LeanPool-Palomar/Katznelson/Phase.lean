module
public import Katznelson.Bump

/-! Bound the selected integer by combining a chart on the unit
circle with a second chart on a long circle. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation
abbrev Label := Bool × Bool
variable {P : ℕ} {x y ρ ν : ℝ} {e : ℤ}

def Tracks (P : ℕ) (ν x y : ℝ) (e : ℤ) : Prop :=
  ∃ j : ℤ, |y-x-((j:ℝ)*P+(e:ℝ))| ≤ ν

def mask (P : ℕ) (x : ℝ) (b : Label) :=
  min (wt x b.1) (wt (x / P) b.2)

def pick (P : ℕ) (x : ℝ) (b : Label) : ℤ :=
  slot x b.1 - (P:ℤ) * slot (x/P) b.2

theorem mask_peak (P : ℕ) (x : ℝ) : Peaked (mask P x) := by
  obtain ⟨b,hb⟩ := (wt_peak x).2
  obtain ⟨c,hc⟩ := (wt_peak (x/P)).2
  exact ⟨fun i => ⟨le_min ((wt_peak _).1 _).1 ((wt_peak _).1 _).1,
    (min_le_left _ _).trans ((wt_peak _).1 _).2⟩,⟨b,c⟩,by simp [mask,hb,hc]⟩

theorem slot_error (x : ℝ) (b : Bool) : |x - (slot x b:ℝ)| ≤ 1 := by
  have h := abs_le.mp (abs_sub_round (x - bias b))
  unfold slot
  rw [abs_le]
  cases b <;> simp [bias] at h ⊢ <;> constructor <;> linarith

theorem pick_bound (hp : 0 < P) (x : ℝ) (b : Label) :
    |pick P x b| ≤ (P:ℤ)+1 := by
  have hp' : (0:ℝ) < P := by positivity
  have hh := mul_le_mul_of_nonneg_left (slot_error (x/P) b.2) hp'.le
  rw [← abs_of_pos hp',← abs_mul,abs_of_pos hp',mul_sub,mul_div_cancel₀ _ hp'.ne'] at hh
  have he := abs_le.mp hh
  have hf := abs_le.mp (slot_error x b.1)
  have hu : |(slot x b.1:ℝ) - P*(slot (x/P) b.2:ℝ)| ≤ (P:ℝ)+1 := by
    rw [abs_le]; constructor <;> linarith
  unfold pick
  exact_mod_cast hu

structure Scale (ρ : ℝ) where
  P : ℕ
  hp : 0 < P
  ν : ℝ
  hn : 0 < ν
  small : ν ≤ 1/8
  fine : 8 * ν ≤ ρ
  long : 2 ≤ ν * P

theorem scale_exists (h : 0 < ρ) : Nonempty (Scale ρ) := by
  let ν := min (1/8) (ρ/8)
  have hn : 0 < ν := by unfold ν; positivity
  obtain ⟨p,hp⟩ := exists_nat_gt (2/ν)
  have h₀ : (0:ℝ) < p := lt_trans (by positivity) hp
  rw [div_lt_iff₀ hn,mul_comm] at hp
  exact ⟨⟨p,by exact_mod_cast h₀,ν,hn,min_le_left _ _,
    by linarith [show ν ≤ ρ/8 from min_le_right _ _],hp.le⟩⟩

namespace Scale
variable (S : Scale ρ)

theorem differentials (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) :
    ∃ j : ℤ, |y-x-((j * S.P+e : ℤ):ℝ)| ≤ S.ν ∧
      |y/S.P-x/S.P-(j:ℝ)| ≤ S.ν := by
  obtain ⟨j,hj⟩ := h
  refine ⟨j,by push_cast; exact hj,?_⟩
  have hp : 0 < (S.P:ℝ) := by exact_mod_cast S.hp
  have he' : |(e:ℝ)| ≤ 1 := by exact_mod_cast he
  rw [← sub_div,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have ha := abs_le.mp he'
  have hb := abs_le.mp hj
  rw [abs_le]
  constructor <;> linarith [S.long,S.small]

theorem weight (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) (b : Label) :
    |mask S.P y b - mask S.P x b| ≤ ρ := by
  obtain ⟨j,hj,hc⟩ := S.differentials he h
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  exact max_le ((wt_change x y b.1 _).trans ((mul_le_mul_of_nonneg_left hj (by norm_num)).trans S.fine))
    ((wt_change _ _ b.2 _).trans ((mul_le_mul_of_nonneg_left hc (by norm_num)).trans S.fine))

theorem adjust (he : |e| ≤ 1) (h : Tracks S.P S.ν x y e) {b : Label}
    (hx : 0 < mask S.P x b) (hy : 0 < mask S.P y b) :
    pick S.P y b = pick S.P x b + e := by
  obtain ⟨j,hj,hc⟩ := S.differentials he h
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hy
  rw [pick,pick,slot_change h₁ h₃ (hj.trans S.small),slot_change h₂ h₄ (hc.trans S.small)]
  ring

end Scale
end Katznelson.FiniteRotation
end

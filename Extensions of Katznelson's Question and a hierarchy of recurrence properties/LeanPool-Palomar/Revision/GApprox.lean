module
public import Witness.Candidates
public import Katznelson.UniformHits

/-! Integer probes with vanishing real error. The two tie conventions agree on these probes. -/
@[expose] public section
noncomputable section
namespace Katznelson.Expressions
open Finset
open Set Filter Topology Function NilBohr NilBohr.Alweiss Witness


abbrev R := ℕ → ℝ
def Close (L : Filter ℕ) (f g : R) := Tendsto (fun n => f n - g n) L (𝓝 0)
def Zeros (L : Filter ℕ) := ∀ P : SpecialGP,
  Close L (fun n => P.eval n) (fun n => round (P.eval n))

variable {L : Filter ℕ} {f g a b : R}

theorem Close.same (f : R) : Close L f f := by simp only [Close,sub_self]; exact tendsto_const_nhds
theorem Close.change (h : Close L f g) (ha : a =ᶠ[L] f) (hb : b =ᶠ[L] g) : Close L a b :=
  Tendsto.congr' (ha.symm.sub hb.symm) h

theorem Close.plus (hf : Close L f g) (ha : Close L a b) :
    Close L (fun n => f n + a n) (fun n => g n + b n) := by
  have h := Tendsto.add hf ha
  rw [zero_add] at h
  exact h.congr (fun n => by (try dsimp); ring)

theorem Close.minus (hf : Close L f g) (ha : Close L a b) :
    Close L (fun n => f n - a n) (fun n => g n - b n) := by
  have h := Tendsto.sub hf ha
  rw [sub_zero] at h
  exact h.congr (fun n => by (try dsimp); ring)

theorem Close.next (hf : Close L f g) (hg : Close L g a) : Close L f a := by
  have h := Tendsto.add hf hg
  rw [zero_add] at h
  exact h.congr (fun n => by ring)

theorem Close.scale (hf : Close L f g) (c : ℝ) :
    Close L (fun n => c*f n) (fun n => c*g n) := by
  have h := Tendsto.const_mul c hf
  rw [mul_zero] at h
  exact h.congr (fun n => by (try dsimp); ring)

theorem Close.pick {z : ℕ → ℤ} (hf : Close L f (fun n => (z n:ℝ))) :
    ∀ᶠ n in L, rnd (f n) = z n := by
  have hh := (show Tendsto _ _ _ from hf).eventually
    (Ioo_mem_nhds (by norm_num : -(1/2:ℝ) < 0) (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [hh] with n hn
  rw [rnd,neg_eq_iff_eq_neg,Int.floor_eq_iff,Int.cast_neg]
  obtain ⟨h,k⟩ := hn
  constructor <;> linarith

end Katznelson.Expressions
end

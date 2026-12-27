module
public import Revision.DGRoute
public import Katznelson.WeightedSignal

/-! Drift and vector-error estimates for a run of elementary steps. -/
@[expose] public section
noncomputable section
namespace Katznelson.FiniteRotation.Rows
open Finset
open Classical


variable {M s P U R : ℕ} (H : Rows 2 M s)
abbrev Output (P : ℕ) := Fin P × Cell

def raw64 (z : H.Seed P) (x : H.Station) (t : ℤ) (q : Output P) :=
  H.osc z 0 (x.p q.2) (fun _ => t) (q.1,true)

variable {H} {x y : H.Station} {a : Move 2} {l : ℕ} {e b : ℤ}

theorem Link.raw (h : H.Link x y a) (z : H.Seed P) (t : ℤ) (q : Output P) :
    ‖H.raw64 z y (t + lead a 0) q - ch (later a 0) (root s) * H.raw64 z x t q‖ ≤ 16 := by
  cases a with
  | some i =>
    apply H.osc_main z 0 i (h q.2)
    intro j hj
    have : j = 0 := Fin.ext (by omega)
    rw [this]
  | none =>
    have hs : H.Side (H.dummy (x.p q.2) 0) (H.dummy (y.p q.2) 0) := h q.2
    simp only [lead,reduceCtorEq,↓reduceIte,add_zero,later,ch_0,one_mul]
    exact H.osc_side z 0 hs (fun _ => t) (q.1,true)

theorem Run.raw (h : H.Run l x y e b) (z : H.Seed P) (t : ℤ) (q : Output P) :
    ‖H.raw64 z y (t+e) q - ch b (root s) * H.raw64 z x t q‖ ≤ 16*l := by
  induction h generalizing t with
  | refl => simp
  | @more l x y w e b a h _ ih =>
    rw [← add_assoc,add_comm (later a 0),ch_add,mul_assoc]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (ch b (root s)*H.raw64 z y (t+lead a 0) q) _).trans
    rw [← mul_sub,norm_mul,ch_norm,one_mul,Nat.cast_succ]
    exact (add_le_add (ih _) (h.raw z t q)).trans (by linarith)

theorem Run.size (h : H.Run l x y e b) (z : H.Seed P) (t : ℤ) :
    |‖H.raw64 z y (t+e)‖ - ‖H.raw64 z x t‖| ≤ 16*l := by
  have ha : ‖H.raw64 z y (t+e) - ch b (root s) • H.raw64 z x t‖ ≤ 16*l :=
    (pi_norm_le_iff_of_nonneg (by positivity)).mpr (h.raw z t)
  simpa [norm_smul] using (abs_norm_sub_norm_le _ _).trans ha

theorem Run.limit (h : H.Run l x y e b) : |e| ≤ (l:ℤ) := by
  induction h with
  | refl => simp
  | @more l x y w e b a _ _ ih =>
    have := lead_bound a (0 : Fin 2)
    have := abs_add_le (lead a 0) e
    omega

theorem zone_of_norm (z : H.Seed P) (x : H.Station) {t : ℤ} (ht : |t| ≤ U)
    (h : ‖H.raw64 z x t‖ ≤ R) : H.Zone 0 z U R x := by
  obtain ⟨d,hd⟩ := encode (fun _ : Fin 2 => t) (fun _ => ht)
  refine ⟨0,le_rfl,d,fun q => ?_⟩
  rw [hd]
  exact (norm_le_pi_norm (H.raw64 z x t) q).trans h

theorem Run.height (z : H.Seed P) {g : Fin 2 → H.Station → ℝ} {ν : ℝ}
    (hg : ∀ i x y e, H.Step64 i z U R x y e → |g i y - g i x - e| ≤ ν)
    (h : H.Run l x y e b) {t : ℤ} (ht : |t| + l ≤ U)
    (hx : ‖H.raw64 z x t‖ + 16*l ≤ R) :
    |g 0 y - g 0 x - e| ≤ l * ν := by
  induction h generalizing t with
  | refl => simp
  | @more l x y w e b a h k ih =>
    have hs := lead_bound a (0 : Fin 2)
    have hm := (h.toRun.size z t)
    simp only [Nat.cast_one,mul_one,abs_le] at hm
    rw [Nat.cast_succ] at hx
    have hy : ‖H.raw64 z y (t+lead a 0)‖ + 16*l ≤ R := by linarith
    have := abs_add_le t (lead a (0 : Fin 2))
    have hu : |t+lead a 0| + l ≤ U := by omega
    have hi := ih hu hy
    have hx' := zone_of_norm (R := R) (U := U) z x (t := t) (by omega)
      (by linarith [show (0:ℝ) ≤ ↑l by positivity])
    have hy' := zone_of_norm (R := R) (U := U) z y (t := t+lead a 0) (by omega)
      (by linarith [show (0:ℝ) ≤ ↑l by positivity])
    have he := hg 0 x y (lead a 0) ⟨hx',hy',a,.inl ⟨h,rfl⟩⟩
    rw [abs_le] at hi he ⊢
    push_cast
    constructor <;> linarith

end Katznelson.FiniteRotation.Rows
end

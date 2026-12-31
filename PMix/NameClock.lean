module

public import PMix.Safe

/-! # Finite-valued tower names along a first-return clock -/
@[expose] public section
noncomputable section
open PMix.Rauzy Set Filter
open scoped Topology
namespace PMix.Cuts

variable {d : ℕ}

structure Clock (p : Rows (Fin d)) (x : Fin d → ℝ) (h : Fin d → ℕ)
    (T : ℝ → ℝ) (f : ℝ → ℝ) : Prop where
  valid : p.Valid
  width : ∀ i, 0 < x i
  pos : ∀ i, 0 < h i
  arrival : ∀ i, ∀ u ∈ piece p.top x i, T^[h i] u = p.iet x u
  letter : ∀ i, ∀ u ∈ piece p.top x i, ∀ v ∈ piece p.top x i,
    ∀ a < h i, f (T^[a] u) = f (T^[a] v)

namespace Clock
variable {p : Rows (Fin d)} {x : Fin d → ℝ} {h : Fin d → ℕ}
    {T f : ℝ → ℝ} (C : Clock p x h T f) {t : ℝ}
include C

theorem translation {i : Fin d} {r : ℝ} (ht : t ∈ piece p.top x i)
    (hu : t+r ∈ piece p.top x i) : p.iet x (t+r) = p.iet x t + r := by
  rw [C.valid.iet_apply C.width ht,C.valid.iet_apply C.width hu]
  ring

theorem forward (a : ℕ) (ht : t ∈ base x) {L : Filter ℝ} (hL : L ≤ 𝓝 0)
    (hr : Ahead p x t ∨ ∀ᶠ r in L, 0 ≤ r) :
    ∀ᶠ r in L, f (T^[a] (t+r)) = f (T^[a] t) := by
  induction a using Nat.strong_induction_on generalizing t with
  | h a ih =>
    obtain ⟨i,hi⟩ := C.valid.top_cover ht
    have ht' : Tendsto (fun r : ℝ ↦ t+r) L (𝓝 t) := by
      simpa using (tendsto_id.mono_left hL).const_add t
    have hl : ∀ᶠ r in L, position p.top x i ≤ t+r := by
      rcases hr with hf|hf
      · have h₀ := hi.1.lt_of_ne fun he ↦ hf 0 ⟨i,he.symm⟩
        exact (ht'.eventually (lt_mem_nhds h₀)).mono fun _ h ↦ h.le
      exact hf.mono fun _ h ↦ hi.1.trans (le_add_of_nonneg_right h)
    have hu : ∀ᶠ r in L, t+r ∈ piece p.top x i := hl.and (ht'.eventually (gt_mem_nhds hi.2))
    by_cases hs : a < h i
    · exact hu.mono fun _ h ↦ C.letter i _ h _ hi a hs
    have hnext : Ahead p x (p.iet x t) ∨ ∀ᶠ r in L, 0 ≤ r :=
      hr.imp_left Ahead.next
    have hrec := ih (a-h i) (Nat.sub_lt (by have := C.pos i; omega) (C.pos i))
      (C.valid.iet_mem C.width hi) hnext
    filter_upwards [hu,hrec] with r hr' he
    rw [← Nat.sub_add_cancel (le_of_not_gt hs), Function.iterate_add_apply,
      Function.iterate_add_apply,C.arrival _ _ hi,C.arrival _ _ hr',C.translation hi hr']
    exact he

end Clock
end PMix.Cuts

module
public import Katznelson.ProbeHigh

/-! Only exceptional coordinates are recorded in a ticket. Every unrecorded coordinate uses the same prescribed rotation, rounded to its own grid. -/
@[expose] public section
noncomputable section
namespace Katznelson.Probes
open Finset FiniteRotation
open scoped ComplexConjugate

variable {m r M d s : ℕ} {q : Axis r m → ℕ} [∀ i, NeZero (q i)]

abbrev Ticket (q : Axis r m → ℕ) (d : ℕ) :=
  Fin d → Option (Σ i, ZMod (q i))

def fallback (s : ℕ) (u : Ticket q d) : Grid q := by
  classical
  exact fun i => if h : ∃ z, ∃ j, u j = some ⟨i,z⟩ then h.choose
    else (tuning (q i) s 1 : ZMod (q i))

omit [∀ i, NeZero (q i)] in
theorem record (B : Finset (Axis r m)) (hb : B.card ≤ d) (a : Grid q) :
    ∃ u : Ticket q d, ∀ i z, (∃ j, u j = some ⟨i,z⟩) ↔ i ∈ B ∧ z = a i := by
  classical
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card (Fin d) by simpa)
  let f (i : B) : Option (Σ j, ZMod (q j)) := some ⟨i.val,a i.val⟩
  let u : Ticket q d := Function.extend e f (fun _ => none)
  refine ⟨u,fun i z => ⟨?_,?_⟩⟩
  · rintro ⟨j,hj⟩
    by_cases he : ∃ b, e b = j
    · obtain ⟨b,rfl⟩ := he
      rw [show u (e b) = some ⟨b.val,a b.val⟩ from e.injective.extend_apply f _ b] at hj
      cases hj
      exact ⟨b.property,rfl⟩
    simp [u,he] at hj
  rintro ⟨hi,rfl⟩
  exact ⟨e ⟨i,hi⟩,e.injective.extend_apply f _ _⟩

theorem compress (hq : ∀ i, M^2 < q i) (hM : Real.pi ≤ M)
    {a : Grid q} (he : Edge s d M a) :
    ∃ u : Ticket q d, ∀ i, ‖signal (a i) - signal (fallback s u i)‖ ≤ 4/(M:ℝ) := by
  classical
  obtain ⟨B,hb,h⟩ := he
  obtain ⟨u,hu⟩ := record B hb a
  refine ⟨u,fun i => ?_⟩
  unfold fallback
  split
  · rename_i he
    rw [(hu _ _).mp he.choose_spec |>.2,sub_self,norm_zero]
    positivity
  rename_i he
  have hi : i ∉ B := fun hi => he ⟨a i,(hu _ _).mpr ⟨hi,rfl⟩⟩
  rw [sig_int]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (ch 1 (root s)) _).trans
  rw [norm_sub_rev (ch 1 _)]
  exact (add_le_add (h i hi) (tuned (hq i) hM _ _)).trans (le_of_eq (by ring))

end Katznelson.Probes
end

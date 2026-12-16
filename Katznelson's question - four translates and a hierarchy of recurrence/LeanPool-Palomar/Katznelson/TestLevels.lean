module
public import Katznelson.TheoremA
public import Katznelson.TheoremB

/-! Monotonicity of the tests and the finite intersection identity. No common bound on the number of measures across systems is required. -/
@[expose] public section
noncomputable section
namespace Katznelson.Paper
open Set MeasureTheory TopologicalSpace Filter Topology


variable {R : Set ℕ} {m n : ℕ}

theorem weaker_level (h : TRn n R) (hmn : m ≤ n) : TRn m R := by
  intro X τ c e a b ne T hm hq
  obtain ⟨i⟩ := hq
  exact h T hm ⟨i.trans ⟨Fin.castLE hmn,Fin.castLE_injective hmn⟩⟩

theorem finite_intersection : TRfin R ↔ ∀ n : ℕ, 1 ≤ n → TRn n R := by
  constructor
  · intro h n _ X τ c e a b ne T hm hq
    obtain ⟨i⟩ := hq
    exact h T hm (Finite.of_injective _ i.injective)
  · intro h X τ c e a b ne T hm hq
    let _ : Finite T.Boundary := hq
    let _ := Fintype.ofFinite T.Boundary
    have ht : TRn (Fintype.card T.Boundary) R := weaker_level (h (Fintype.card T.Boundary + 1) (by omega))
      (Nat.le_succ (Fintype.card T.Boundary))
    exact ht T hm ⟨(Fintype.equivFin T.Boundary).toEmbedding⟩

theorem count_then_fin (h : TRcount R) : TRfin R := by
  intro X τ c e a b ne T hm hq
  have : Finite T.Boundary := hq
  exact h T hm (inferInstanceAs (Countable T.Boundary))

theorem top_then_count (h : TopRec R) : TRcount R := by
  intro X τ c e a b ne T hm _
  exact h T hm

theorem strict_test_failure {Y : Binary} (hs : Y.Strict) (ha : Y.Avoids R) :
    ¬ TRn 1 R := by
  obtain ⟨_,_,hu⟩ := hs
  apply ha.no_test (Q := fun A => Nonempty (A ↪ Fin 1))
  exact ⟨⟨fun _ => 0,fun μ ν _ => Subtype.ext
    ((hu μ.val μ.property.1).trans (hu ν.val ν.property.1).symm)⟩⟩

end Katznelson.Paper
end

module
public import Covers.Cases

/-! Corollary 29.1, with the eleven consecutive translates on each specific witness. -/
@[expose] public section
noncomputable section
namespace Katznelson.Examples
open Filter Topology Eleven.Tempo

theorem corollary29_1 :
    (∀ n : ℕ, 0 < n →
      ∃ R : Set ℕ, 0 ∉ R ∧
        TRn n R ∧ ¬ TRn (n+1) R ∧
        ∃ Y : Binary, IsClopen Y.one ∧ Y.Avoids R ∧ ElevenHits Y ∧ Nonempty (Fin (n+1) ≃ Y.act.Boundary)) ∧
    (∃ R : Set ℕ, 0 ∉ R ∧
        TRfin R ∧ ¬ TRcount R ∧
        ∃ Y : Binary, IsClopen Y.one ∧ Y.Avoids R ∧ ElevenHits Y ∧ ∃ e : ℕ ≃ Y.act.Boundary,
          Tendsto e atTop (𝓝 (e 0))) ∧
    (∃ R : Set ℕ, 0 ∉ R ∧
        TRcount R ∧ ¬ TopRec R ∧
        HasContinuumWitnesses R ∧
        ∃ Y : Binary, IsClopen Y.one ∧ Y.Avoids R ∧ ElevenHits Y ∧ Nonempty (Profile ≃ₜ Y.act.Boundary)) := by
  refine ⟨?_,?_,?_⟩
  · intro n _
    obtain ⟨R,h0,hg,hb,Y,hY⟩ := bounded_finite n
    exact ⟨R,h0,hg,hb,Y,Y.clopen,hY⟩
  · obtain ⟨R,h0,hg,hb,Y,hY⟩ := bounded_limit
    exact ⟨R,h0,hg,hb,Y,Y.clopen,hY⟩
  obtain ⟨R,h0,hg,hb,hc,Y,hY⟩ := bounded_all
  exact ⟨R,h0,hg,hb,hc,Y,Y.clopen,hY⟩

end Katznelson.Examples
end

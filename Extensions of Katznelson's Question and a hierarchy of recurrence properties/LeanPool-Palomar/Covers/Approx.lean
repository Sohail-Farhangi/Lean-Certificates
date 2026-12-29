module
public import Covers.Engine
public import Revision.TBalance

/-! Uniform control of observables when finite motions are replaced by integer powers. -/
@[expose] public section
noncomputable section
namespace Katznelson.Eleven
open Set TopologicalSpace Filter Topology Function MeasureTheory
open Hull Hull.Motion

variable {X : Type} [TopologicalSpace X]
    {Y : Type} [PseudoMetricSpace Y] (F : X → Y)

def Close (ε : ℝ) (f g : Motion X) := ∀ x, dist (F (f.home x)) (F (g.home x)) < ε

variable {F} {a b c : Motion X} {ε δ : ℝ}

theorem Close.trans (h : Close F ε a b) (h' : Close F δ b c) :
    Close F (ε+δ) a c :=
  fun x => (dist_triangle _ _ _).trans_lt (add_lt_add (h x) (h' x))

theorem Close.right (h : Close F ε a b) (c : Motion X) :
    Close F ε (a*c) (b*c) := fun x => h (c.home x)

theorem Close.product {d : Motion X} (h : Close F ε a b) (h' : Close F δ c d)
    (he : Commute b c) (hf : Commute b d) : Close F (ε+δ) (a*c) (b*d) := by
  apply (h.right c).trans
  rw [he.eq,hf.eq]
  exact h'.right b

theorem Close.inv (h : Close F ε a b) (e : Commute a b) :
    Close F ε a⁻¹ b⁻¹ := by
  have t := (h.right (a⁻¹ * b⁻¹))
  rw [mul_inv_cancel_left,← mul_assoc b,← e.inv_left.eq,mul_assoc,mul_inv_cancel, mul_one] at t
  exact fun x => (dist_comm _ _).trans_lt (t x)

variable [CompactSpace X] [T2Space X]

theorem close_nhds (hf : Continuous F) (he : 0 < ε) (g : Motion X) :
    ∀ᶠ a in 𝓝 g, Close F ε a g := by
  have hc : Continuous (fun p : Motion X × X => dist (F (p.1.home p.2)) (F (g.home p.2))) :=
    (hf.comp (eval_cont continuous_fst continuous_snd)).dist
      (hf.comp (g.home.continuous.comp continuous_snd))
  exact Stack.tube hc (fun _ => by simpa)

theorem realize {S : Loom} (E : S.Engine) {f : S.Space → Y} (hf : Continuous f)
    {g : Motion S.Space} (hg : g ∈ S.moves) (he : 0 < ε) :
    ∃ n : ℕ, Close f ε (E.T^n) g := by
  obtain ⟨_,h,⟨n,rfl⟩⟩ := mem_closure_iff_nhds.mp (E.dense hg) _ (close_nhds hf he g)
  exact ⟨n,h⟩

end Katznelson.Eleven
end

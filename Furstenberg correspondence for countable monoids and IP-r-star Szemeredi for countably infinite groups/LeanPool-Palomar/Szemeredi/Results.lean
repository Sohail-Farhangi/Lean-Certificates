module

public import Szemeredi.Mixed
public import Szemeredi.Law
public import Szemeredi.Idempotents
public import Szemeredi.Corners
public import Szemeredi.Actions

/-! # Exact reduction, one-action theorem and combinatorial consequences -/

@[expose] public section
noncomputable section
open Set MeasureTheory Filter
open scoped Topology
namespace Szemeredi
universe u v
variable {k : ℕ}

theorem orbit_laws (k : ℕ) : CorrelationLaws.{u,v} k :=
  fun _ _ _ _ _ P A hA => P.invariant_orbit_law A hA

/-- Full mixed conclusion from the idempotent assertion on one binary shift. -/
theorem mixed_of_idempotent (hi : IdempotentRecurrence k) (δ : ℝ) (hd : 0 < δ) :
    UniformMixed.{u,v} k δ :=
  mixed_reduction hi (orbit_laws k) δ hd

/-- No recurrence hypothesis in the one-action theorem. -/
theorem mixed_one (δ : ℝ) (hd : 0 < δ) : UniformMixed.{u,v} 1 δ :=
  mixed_of_idempotent idempotentRecurrence_one δ hd

attribute [local instance] Ultrafilter.mul

theorem idempotent_of_mixed (h : ∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) :
    IdempotentRecurrence k := by
  intro μ hi hm p hp
  let P := symbolicSystem hi
  let A := mainEvent k
  obtain ⟨r,ε,η,R,Q,γ,_,hε,_,_,hr⟩ := h _ hm measureReal_le_one
  have hip : IPstar r (above (P.corr A) ε) :=
    (hr Gamma (ShiftSpace k) P A (isClopen_mainEvent k).isClosed.measurableSet le_rfl).1
  obtain ⟨c, hc⟩ := P.limit_event (P.corner A) p
  change Tendsto (P.corr A) p (𝓝 c) at hc
  have ev : ∀ᶠ g in (p : Filter Gamma), ε < P.corr A g := hip.mem_idempotent p hp
  have hle : ε ≤ c := ge_of_tendsto hc (ev.mono fun _ hx => hx.le)
  have he : P.corr A = fun g => (μ : Measure (ShiftSpace k)).real (cornerEvent k g) := by
    funext g
    rw [PSystem.corr,show P.corner A g = cornerEvent k g from symbolic_corner hi g]
    rfl
  rw [he] at hc
  exact ⟨c,hε.trans_le hle,hc⟩

/-- The only unproved input in the arbitrary-length reduction is also necessary.
The statement uses ordinary small types in the reverse implication. -/
theorem mixed_iff_idempotent (k : ℕ) :
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 → UniformMixed.{0,0} k δ) ↔ IdempotentRecurrence k :=
  ⟨idempotent_of_mixed,fun hi δ hd _ => mixed_of_idempotent hi δ hd⟩

def UniformCorners (k : ℕ) (δ : ℝ) : Prop :=
  ∃ (r : ℕ) (ε η : ℝ) (R Q : ℕ → ℕ) (γ : ℕ → ℝ),
    0 < r ∧ 0 < ε ∧ 0 < η ∧ (∀ s, s ≤ R s ∧ 0 < Q s ∧ 0 < γ s) ∧
    ∀ (G : Type u) [Group G] [Countable G] (B : Set (Fin k → G)), δ ≤ dmp B →
      Rich r η R Q γ (cornerParameters B ε) ∧ Rich r η R Q γ (cornerParameters B 0)

theorem corners_of_mixed {δ : ℝ} (h : UniformMixed.{u,u} k δ) : UniformCorners.{u} k δ := by
  obtain ⟨r,ε,η,R,Q,γ,hr,hε,hη,hγ,hR⟩ := h
  refine ⟨r,ε,η,R,Q,γ,hr,hε,hη,hγ,?_⟩
  intro G _ _ B hB
  exact corners (r := r) (η := η) (R := R) (Q := Q) (γ := γ) (hR G) hε B hB

theorem corners_one (δ : ℝ) (hd : 0 < δ) : UniformCorners.{u} 1 δ :=
  corners_of_mixed (mixed_one δ hd)

variable {G : Type u} [Group G] {N : Set G} {r q s : ℕ} {γ : ℝ}

/-- Products are read from the end of the input list. -/
def DecreasingIP (r : ℕ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ x ∈ FP l.reverse, x ∈ N

theorem IPstar.decreasing (h : IPstar r N) : DecreasingIP r N :=
  fun l hl => h l.reverse (by simpa only [List.length_reverse] using hl)

def DecreasingMixed (s r q : ℕ) (γ : ℝ) (N : Set G) : Prop :=
  ∀ l : List G, l.length = r → ∃ h : List G,
    Blocks l.reverse h ∧ h.length = s ∧ (↑(fullFP h) : Set G) ⊆ N ∧
    DecreasingIP q (common N (fullFP h)) ∧ γ ≤ dmp (common N (fullFP h))

theorem Mixed.decreasing (h : Mixed s r q γ N) : DecreasingMixed s r q γ N := by
  intro l hl
  obtain ⟨t,hb,ht,hs,hi,hd⟩ := h l.reverse (by simpa using hl)
  exact ⟨t,hb,ht,hs,hi.decreasing,hd⟩

end Szemeredi

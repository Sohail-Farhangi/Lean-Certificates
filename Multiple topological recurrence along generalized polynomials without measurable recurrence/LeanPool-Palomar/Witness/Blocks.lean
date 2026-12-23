module
public import Witness.Asymptotic
public import Witness.Generation
/-! The block filter enforces simultaneous convergence for all
lags in a block and passes to the actual set of times. -/
@[expose] public section
noncomputable section
namespace Witness
open Filter Set
open scoped Topology

def blocks (T : ℕ → Tile) : Filter (ℕ × ℕ) :=
  comap Prod.fst atTop ⊓ principal {p | p.2 ∈ (T p.1).moves}

instance (T : ℕ → Tile) : (blocks T).IsCountablyGenerated := by
  unfold blocks
  infer_instance

variable {T : ℕ → Tile} {P : ℕ → ℕ}

theorem blocks_iff {p : ℕ × ℕ → Prop} :
    (∀ᶠ i in blocks T, p i) ↔ ∀ᶠ j in atTop, ∀ d ∈ (T j).moves, p (j,d) := by
  constructor
  · intro h
    obtain ⟨A,hA,hs⟩ := mem_comap.mp (mem_inf_principal.mp h)
    filter_upwards [hA] with j hj
    exact fun d hd => hs (a := (j,d)) hj hd
  · intro h
    exact mem_inf_principal.mpr (mem_comap.mpr
      ⟨_,h,fun i hi hd => hi i.2 hd⟩)

theorem blocks_fst (T : ℕ → Tile) : Tendsto Prod.fst (blocks T) atTop :=
  tendsto_comap.mono_left inf_le_left

def timeAt (P : ℕ → ℕ) (p : ℕ × ℕ) := atTime (P p.1*p.2)

theorem time_eventually {p : ZZ → Prop} (h : ∀ᶠ i in blocks T, p (timeAt P i)) :
    ∀ᶠ n in times (along T P), p n := by
  have hh : ∀ᶠ n in via (along T P), p (atTime n) := via_along (blocks_iff.mp h)
  obtain ⟨M,hM⟩ := via_iff.mp hh
  apply mem_inf_principal.mpr
  apply mem_cofinite.mpr
  refine ((finite_lt_nat M).image atTime).subset ?_
  intro g hg
  change ¬(g ∈ atTime '' along T P → p g) at hg
  obtain ⟨⟨n,hn,rfl⟩,hng⟩ := not_imp.mp hg
  exact ⟨n,lt_of_not_ge fun e => hng (hM n e hn),rfl⟩

theorem time_limit {Y : Type*} {l : Filter Y} {f : ZZ → Y}
    (h : Tendsto (fun i => f (timeAt P i)) (blocks T) l) :
    Tendsto f (times (along T P)) l :=
  fun _ hs => time_eventually (h hs)
end Witness

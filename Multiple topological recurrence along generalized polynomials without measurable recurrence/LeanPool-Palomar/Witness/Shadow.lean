module
public import Witness.Old
/-! Short representatives of a long displacement inside the source tower. -/
@[expose] public section
noncomputable section
namespace Witness.Tower.Plan
open MeasureTheory Filter Set
variable {X : Type*} [MeasurableSpace X] {C : Clock X} (B : Plan C) (T : ℕ → Tile)

def turn (θ : Bit) (p : Point X) := (p.1,θ+p.2)
def shadow (θ : Bit) (t : ℤ) (p : Point X) :=
  turn θ ((B.system T).act (Multiplicative.ofAdd t) p)

theorem shadow_preserves (θ : Bit) (t : ℤ) :
    MeasurePreserving (B.shadow T θ t) C.law C.law := by
  have hm : MeasurePreserving (turn θ) C.law C.law :=
    (MeasurePreserving.id C.R.measure).prod (measurePreserving_add_left coin θ)
  exact hm.comp ((B.system T).preserves _)

theorem shadow_step (θ : Bit) (t : ℤ) (p : Point X) :
    (B.system T).act step (B.shadow T θ t p) = B.shadow T θ (t+1) p := by
  have he : Multiplicative.ofAdd (t+1) = step * Multiplicative.ofAdd t := by
    rw [add_comm]; rfl
  rw [shadow,shadow,he,(B.system T).act_mul,Function.comp_apply]
  let y := (B.system T).act (Multiplicative.ofAdd t) p
  change (B.base.act step y.1,B.coc T step y.1 + (θ + y.2)) =
    (B.base.act step y.1,θ + (B.coc T step y.1 + y.2))
  rw [add_left_comm]

theorem shadow_live {p : Point X} (hp : B.regular p.1) (θ : Bit) (t : ℤ) :
    B.regular (B.shadow T θ t p).1 := live hp _

theorem shadow_view {p : Point X} {j k : ℕ} {t : ℤ} (θ : Bit) (hp : B.regular p.1)
    (hs : B.level j p.1 + 1 < C.P j) (ht : k+1 < C.P j)
    (he : (k : ℤ) = B.level j p.1 + t) :
    B.view T j (B.shadow T θ t p) = (k,(B.view T j p).2 + θ) := by
  have h := B.within T (p := p) (n := Multiplicative.ofAdd t) hp hs ht he
  have hturn (q : Point X) : B.view T j (turn θ q) =
      ((B.view T j q).1,(B.view T j q).2+θ) := by
    simp only [turn,view]
    congr 1
    abel
  rw [shadow,hturn,h]

def Source (j : ℕ) (t : ℤ) (p : Point X) : Prop :=
  B.level j p.1 + 1 < C.P j ∧ ∃ k : ℕ, k+2 < C.P j ∧ (k : ℤ) = B.level j p.1 + t

def Target (j : ℕ) (t : ℤ) : Set (Point X) :=
  {p | B.level j p.1 + 2 < C.P j ∧ ∃ l : ℕ, l+1 < C.P j ∧
    (B.level j p.1 : ℤ) = l+t}

theorem target_meas (j : ℕ) (t : ℤ) : MeasurableSet (B.Target j t) := by
  let S := {k : ℕ | k+2 < C.P j ∧ ∃ l : ℕ, l+1 < C.P j ∧ (k : ℤ) = l+t}
  exact ((B.meas j).comp measurable_fst) (Set.to_countable S).measurableSet

theorem to_source {p : Point X} {j : ℕ} {t : ℤ} {θ : Bit}
    (hp : B.regular p.1) (ht : B.shadow T θ t p ∈ B.Target j t) : B.Source j t p := by
  let y := B.shadow T θ t p
  obtain ⟨hs,l,hl,he⟩ := ht
  have hy : B.regular y.1 := B.shadow_live T hp θ t
  have hw := local_motion (n := (Multiplicative.ofAdd t)⁻¹) (j := j) hy
    (by change B.level j y.1 + 2 < _ at hs; omega)
    (by change 0 ≤ (B.level j y.1 : ℤ) + -t; change (B.level j y.1 : ℤ) = _ at he; omega)
    (by change (B.level j y.1 : ℤ) + -t + 1 < _; change (B.level j y.1 : ℤ) = _ at he; omega)
  have hv := hw.1
  change (B.level j (B.base.act (Multiplicative.ofAdd t)⁻¹
    (B.base.act (Multiplicative.ofAdd t) p.1)) : ℤ) = B.level j y.1 + -t at hv
  rw [undo] at hv
  change (B.level j y.1 : ℤ) = _ at he
  exact ⟨by omega,_,hs,by change (B.level j y.1 : ℤ) = _; omega⟩
end Witness.Tower.Plan

module

public import PMix.SectorTrip

/-! # Infinitude of the sector component of each interior point -/
@[expose] public section
noncomputable section
namespace PMix.Sectors
open Set PMix.Reversal
open scoped Fin.CommRing
variable {X Γ : Type*} {g : Γ → X → X} {K : Subfield ℝ} {e : K}
    {n : ℕ} [NeZero n] {H V : Axis K g}


namespace Chart
variable {B : Board e n} (C : Chart B H V)


def Interior (z : X) := ∃ i x y, x ∈ Ioo 0 (B.w i) ∧ y ∈ Ioo 0 (B.r i) ∧
  z = C.put (B.L i + x) y

theorem access {z : X} (h : C.Interior z) : Access C.slits z := by
  refine ⟨C.near z,?_,B.period,B.independent,C.trip z⟩
  obtain ⟨i,x,y,hx,hy,rfl⟩ := h
  let ε := min (min x (B.w i - x)) (min y (B.r i - y))
  have he : 0 < ε := lt_min (lt_min hx.1 (sub_pos.mpr hx.2)) (lt_min hy.1 (sub_pos.mpr hy.2))
  refine ⟨fun z ↦ (C.read z).2,ε,he,?_⟩
  intro u hu
  change ‖((u.1:ℝ),(u.2:ℝ))‖ < ε at hu
  simp only [Prod.norm_def,Real.norm_eq_abs,max_lt_iff,ε,lt_min_iff] at hu
  have hx' : x + (u.1:ℝ) ∈ Ico 0 (B.w i) :=
    ⟨by linarith [(abs_lt.mp hu.1.1.1).1],by linarith [(abs_lt.mp hu.1.2.1).2]⟩
  have hy' : y + (u.2:ℝ) ∈ Ico 0 (B.r i) :=
    ⟨by linarith [(abs_lt.mp hu.2.1.2).1],by linarith [(abs_lt.mp hu.2.2.2).2]⟩
  have h1 : x ∈ Ico 0 (B.w i) := Ioo_subset_Ico_self hx
  have h2 : y ∈ Ico 0 (B.r i) := Ioo_subset_Ico_self hy
  dsimp only
  rw [C.along _ _ _ _ h1 hx' h2,C.up _ (B.inside hx'),C.onTile _ _ _ hx' hy',
      C.onTile _ _ _ h1 h2]
  simp

theorem region (hm : Moves g) {z : X} (h : C.Interior z) : HasRegion g z := by
  obtain ⟨P⟩ := C.passage
  exact (C.access h).region P hm (by have := B.many; omega)

end Chart
end PMix.Sectors

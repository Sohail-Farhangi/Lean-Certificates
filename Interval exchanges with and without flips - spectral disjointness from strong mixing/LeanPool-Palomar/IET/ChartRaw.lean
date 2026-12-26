module
public import IET.ChartInduction

/-! # Converting an unscaled partition into a chart induction -/

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
namespace IET.Chart
noncomputable section

variable {T : ℝ → ℝ} {ι κ : Type} [Fintype ι] [Fintype κ]
    {L : Layout ι} {P : Layout κ} {C : Base} {i : ι} {j : κ}
    {r : ι → ℝ}

structure Row (C : Base) (w x : κ → ℝ) : Prop where
  inside : ∀ j, C.u ≤ x j ∧ x j + w j ≤ C.u + C.a
  disjoint : Pairwise (fun i j => Disjoint (Ioo (x i) (x i + w i)) (Ioo (x j) (x j + w j)))

structure Raw (C : Base) (κ : Type) [Fintype κ] where
  x : κ → ℝ
  y : κ → ℝ
  w : κ → ℝ
  pos : ∀ j, 0 < w j
  sum : ∑ j, w j = C.a
  top : Row C w x
  bot : Row C w y

def Base.scale (C : Base) (x : ℝ) := (x-C.u)/C.a

theorem Base.scaled (C : Base) (x w z : ℝ) :
    z ∈ Ioo (C.scale x) (C.scale x + w / C.a) ↔ C.coord z ∈ Ioo x (x+w) := by
  unfold scale coord
  rw [mem_Ioo,mem_Ioo,← add_div,div_lt_iff₀ C.pos,lt_div_iff₀ C.pos]
  constructor <;> rintro ⟨hl,hr⟩ <;> constructor <;> linarith

namespace Row
variable {w x : κ → ℝ} (h : Row C w x)
include h

omit [Fintype κ] in
theorem bounds (j : κ) :
    0 ≤ C.scale (x j) ∧ C.scale (x j) + w j / C.a ≤ 1 := by
  refine ⟨div_nonneg (sub_nonneg.mpr (h.inside j).1) C.pos.le,?_⟩
  unfold Base.scale
  rw [← add_div,div_le_iff₀ C.pos]
  linarith [(h.inside j).2]

omit [Fintype κ] in
theorem scaled :
    Pairwise (fun i j => Disjoint (Ioo (C.scale (x i)) (C.scale (x i) + w i / C.a))
      (Ioo (C.scale (x j)) (C.scale (x j) + w j / C.a))) :=
  fun _ _ hij => disjoint_left.mpr fun _ hz hw =>
    disjoint_left.mp (h.disjoint hij) ((C.scaled _ _ _).mp hz) ((C.scaled _ _ _).mp hw)
end Row

namespace Raw
variable (Q : Raw C κ)

def layout : Layout κ where
  x j := C.scale (Q.x j)
  y j := C.scale (Q.y j)
  w j := Q.w j / C.a
  pos j := div_pos (Q.pos j) C.pos
  sum := by rw [← Finset.sum_div, Q.sum, div_self C.pos.ne']
  domain := Q.top.bounds
  target := Q.bot.bounds
  disjoint := Q.top.scaled
  disjoint_image := Q.bot.scaled

theorem mem {z : ℝ} (h : z ∈ Q.layout.openCell j) :
    C.coord z ∈ Ioo (Q.x j) (Q.x j + Q.w j) := (C.scaled _ _ _).mp h

theorem shift (j : κ) : C.a * Q.layout.shift j = Q.y j - Q.x j := by
  change C.a * ((Q.y j-C.u)/C.a - (Q.x j-C.u)/C.a) = _
  rw [← sub_div,mul_div_cancel₀ _ C.pos.ne']
  ring

theorem single (i : ι) (hx : L.x i = Q.x j) (hy : L.y i = Q.y j) (hw : Q.w j ≤ L.w i) :
    Walk L C (Q.layout.openCell j) 0 [i] ∧ cost L.shift [i] = C.a * Q.layout.shift j := by
  constructor
  · apply Walk.single
    intro z hz
    rw [add_zero]
    have hh := Q.mem hz
    exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [Q.shift]
  simp [Layout.shift,hx,hy]

theorem compare (h : Minimal T L r)
    (hw : ∀ j, ∃ w, Walk L C (Q.layout.openCell j) 0 w ∧
      cost L.shift w = C.a * Q.layout.shift j) :
    Fintype.card ι ≤ Fintype.card κ := by
  choose w h₁ h₂ using hw
  exact Induction.card h (show Induction L Q.layout C from ⟨w,h₁,h₂⟩)

end Raw

theorem Minimal.block (h : Minimal T L r) (C : Base) (g : κ ↪ ι)
    (hs : ∑ j, L.w (g j) = C.a)
    (hx : ∀ j, C.u ≤ L.x (g j) ∧ L.x (g j) + L.w (g j) ≤ C.u + C.a)
    (hy : ∀ j, C.u ≤ L.y (g j) ∧ L.y (g j) + L.w (g j) ≤ C.u + C.a) :
    Fintype.card ι ≤ Fintype.card κ := by
  let Q : Raw C κ := ⟨L.x ∘ g,L.y ∘ g,L.w ∘ g,fun _ => L.pos _,hs,
    ⟨hx,fun _ _ hne => L.disjoint (g.injective.ne hne)⟩,
    ⟨hy,fun _ _ hne => L.disjoint_image (g.injective.ne hne)⟩⟩
  exact Q.compare h fun j => ⟨[g j], Q.single (g j) rfl rfl le_rfl⟩

theorem Minimal.no_fixed (h : Minimal T L r) (hc : 2 ≤ Fintype.card ι) (i : ι) :
    L.x i ≠ L.y i := by
  intro he
  let C : Base := ⟨L.x i,L.w i,L.pos i,(L.domain i).1,(L.domain i).2⟩
  let g : Unit ↪ ι := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  have hb := h.block C g (by simp [g,C]; rfl) (fun _ => ⟨le_rfl,le_rfl⟩)
    (fun _ => by change L.x i ≤ L.y i ∧ L.y i + L.w i ≤ L.x i + L.w i; rw [he]; exact ⟨le_rfl,le_rfl⟩)
  simp only [Fintype.card_unit] at hb
  omega

end
end IET.Chart

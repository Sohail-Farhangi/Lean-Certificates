module

public import IET.Endpoint
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Nodup

/-!
# Vertex potentials for a cycle on two orders
No conditions are imposed on the units beyond invertibility. The two lists need
only enumerate the alphabet without repetition; the empty alphabet is allowed.
-/

@[expose] public section

namespace IET.Vertex

open IET.Endpoint

variable {ι F : Type*}

def OrderList (u : List ι) : Prop := u.Nodup ∧ ∀ i, i ∈ u

def Paths (u v : List ι) (d : Data ι F) (c e : F) : Prop :=
  Path d.L d.R c u e ∧ Path d.l d.r c v e

theorem path_congr {a b a' b' : ι → F} {x z : F} {u : List ι}
    (h : Path a b x u z) (ha : ∀ i ∈ u, a' i = a i) (hb : ∀ i ∈ u, b' i = b i) :
    Path a' b' x u z := by
  induction u generalizing x with
  | nil => exact h
  | cons i u ih =>
    rw [Path] at h ⊢
    rw [ha i (List.mem_cons_self ..), hb i (List.mem_cons_self ..)]
    exact ⟨h.1, ih h.2 (fun j hj ↦ ha j (List.mem_cons_of_mem i hj))
      (fun j hj ↦ hb j (List.mem_cons_of_mem i hj))⟩

variable [Field F]

/-- Integrate arbitrary edge increments starting at the prescribed vertex. -/
theorem path_exists (u : List ι) (hu : u.Nodup) (y : ι → F) (c : F) :
    ∃ a : ι → F, Path a (fun i ↦ a i + y i) c u (c + (u.map y).sum) := by
  classical
  induction u generalizing c with
  | nil => exact ⟨0, by simp [Path]⟩
  | cons i u ih =>
    obtain ⟨hi,hnd⟩ := List.nodup_cons.mp hu
    obtain ⟨a,ha⟩ := ih hnd (c + y i)
    let a' := Function.update a i c
    have he (j) (hj : j ∈ u) : a' j = a j :=
      Function.update_of_ne (fun h : j = i ↦ hi (h ▸ hj)) _ _
    have hci : a' i = c := Function.update_self ..
    refine ⟨a', ?_⟩
    rw [Path, hci, List.map_cons, List.sum_cons, ← add_assoc]
    exact ⟨rfl, path_congr ha he (fun j hj ↦ by rw [he j hj])⟩

theorem path_end {a b : ι → F} {c e : F} {u : List ι}
    (h : Path a b c u e) (y : ι → F) (hy : ∀ i, b i - a i = y i) :
    e = c + (u.map y).sum := by
  induction u generalizing c with
  | nil => simp [Path] at h ⊢; exact h.symm
  | cons i u ih =>
    rw [Path] at h
    rw [ih h.2, List.map_cons, List.sum_cons, ← h.1, ← hy i]
    ring

/-- If the increments agree, then the choice of initial point accounts for every
possible difference, on the entire path. -/
theorem path_shift {a b a' b' : ι → F} {c e c' e' : F} {u : List ι}
    (h : Path a b c u e) (h' : Path a' b' c' u e')
    (hy : ∀ i, b' i - a' i = b i - a i) (t : F) (hc : c' = c + t) :
    e' = e + t ∧ ∀ i ∈ u, a' i = a i + t ∧ b' i = b i + t := by
  induction u generalizing c c' with
  | nil =>
    rw [Path] at h h'
    exact ⟨h' ▸ h ▸ hc, by simp⟩
  | cons i u ih =>
    rw [Path] at h h'
    have ha : a' i = a i + t := by rw [h'.1, h.1, hc]
    have hb : b' i = b i + t := by rw [← sub_add_cancel (b' i) (a' i), hy, ha]; ring
    obtain ⟨he,hr⟩ := ih h.2 h'.2 hb
    refine ⟨he, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with heq|ht
    · subst j
      exact ⟨ha,hb⟩
    exact hr j ht

def bottom (q : ι → Fˣ) (y : ι → F) : ι → F := fun i ↦ ↑(q i)⁻¹ * y i

theorem bottom_eq {q : ι → Fˣ} {d : Data ι F} (h : Fits q d) (i : ι) :
    d.r i - d.l i = bottom q (cycle d) i := by
  rw [bottom, cycle, h, ← mul_assoc, Units.inv_mul, one_mul]

/-- Simultaneously translate all four endpoint families. -/
def shift (d : Data ι F) (t : F) : Data ι F :=
  ⟨fun i ↦ d.L i + t, fun i ↦ d.R i + t, fun i ↦ d.l i + t, fun i ↦ d.r i + t⟩

theorem cochain_shift (q : ι → Fˣ) (d : Data ι F) (t : F) (i : ι) :
    cochain q (shift d t) i = cochain q d i - ((q i : F) - 1) * t := by
  simp only [cochain, shift]
  ring

theorem unique_up_to_constant {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    {q : ι → Fˣ} {d d' : Data ι F} {c e c' e' : F}
    (hd : Fits q d) (hd' : Fits q d') (h : Paths u v d c e) (h' : Paths u v d' c' e')
    (hy : cycle d' = cycle d) :
    e' = e + (c' - c) ∧ d' = shift d (c' - c) := by
  have hc : c' = c + (c' - c) := by ring
  obtain ⟨he,ht⟩ := path_shift h.1 h'.1 (fun i ↦ congrFun hy i) _ hc
  have hb (i) : d'.r i - d'.l i = d.r i - d.l i := by
    rw [bottom_eq hd', bottom_eq hd, hy]
  have hs := (path_shift h.2 h'.2 hb _ hc).2
  refine ⟨he, ?_⟩
  have hL : d'.L = (shift d (c' - c)).L := funext fun i ↦ (ht i (hu.2 i)).1
  have hR : d'.R = (shift d (c' - c)).R := funext fun i ↦ (ht i (hu.2 i)).2
  have hl : d'.l = (shift d (c' - c)).l := funext fun i ↦ (hs i (hv.2 i)).1
  have hr : d'.r = (shift d (c' - c)).r := funext fun i ↦ (hs i (hv.2 i)).2
  exact congrArg₂ (fun a b ↦ Data.mk a b d'.l d'.r) hL hR |>.trans
    (congrArg₂ (Data.mk (shift d (c' - c)).L (shift d (c' - c)).R) hl hr)

variable [Fintype ι]

def Balanced (q : ι → Fˣ) (y : ι → F) : Prop :=
  ∑ i, y i = ∑ i, bottom q y i

theorem sum_order {u : List ι} (hu : OrderList u) (y : ι → F) :
    (u.map y).sum = ∑ i, y i := by
  classical
  have h : u.toFinset = Finset.univ := Finset.ext fun i ↦ by simp [hu.2 i]
  rw [← List.sum_toFinset y hu.1, h]

theorem balanced_of_paths {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    {q : ι → Fˣ} {d : Data ι F} {c e : F}
    (hd : Fits q d) (h : Paths u v d c e) : Balanced q (cycle d) := by
  have he := path_end h.1 (cycle d) (fun _ ↦ rfl)
  have he' := path_end h.2 _ (bottom_eq hd)
  rw [sum_order hu] at he
  rw [sum_order hv] at he'
  exact add_left_cancel (he.symm.trans he')

/-- Existence with the exact common terminal value. -/
theorem realize {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    {q : ι → Fˣ} {y : ι → F} (hy : Balanced q y) (c : F) :
    ∃ d : Data ι F, Fits q d ∧ Paths u v d c (c + ∑ i, y i) ∧ cycle d = y := by
  obtain ⟨a,ha⟩ := path_exists u hu.1 y c
  obtain ⟨b,hb⟩ := path_exists v hv.1 (bottom q y) c
  rw [sum_order hu] at ha
  rw [sum_order hv, ← show ∑ i, y i = ∑ i, bottom q y i from hy] at hb
  refine ⟨⟨a,fun i ↦ a i + y i,b,fun i ↦ b i + bottom q y i⟩, ?_, ⟨ha,hb⟩, ?_⟩
  · intro i
    change a i + y i - a i = (q i : F) * (b i + bottom q y i - b i)
    rw [add_sub_cancel_left, add_sub_cancel_left, bottom, ← mul_assoc, Units.mul_inv, one_mul]
  · funext i
    exact add_sub_cancel_left _ _

theorem existsUnique_iff {u v : List ι} (hu : OrderList u) (hv : OrderList v)
    (q : ι → Fˣ) (y : ι → F) (c : F) :
    (∃! d : Data ι F, Fits q d ∧ Paths u v d c (c + ∑ i, y i) ∧ cycle d = y) ↔
      Balanced q y := by
  constructor
  · rintro ⟨d,hd, _⟩
    rw [← hd.2.2]
    exact balanced_of_paths hu hv hd.1 hd.2.1
  · intro hy
    obtain ⟨d,hd,hp,he⟩ := realize hu hv hy c
    refine ⟨d, ⟨hd,hp,he⟩, ?_⟩
    rintro d' ⟨hd',hp',he'⟩
    have h := (unique_up_to_constant hu hv hd hd' hp hp' (he'.trans he.symm)).2
    simpa [shift] using h

end IET.Vertex

module

public import IET.Endpoint
public import Mathlib.Data.List.Nodup

/-! # Local changes to a path of endpoint labels -/

@[expose] public section

namespace IET.Endpoint

variable {ι F : Type*}

/-- A path through concatenated lists factors through an intermediate endpoint. -/
theorem path_append {t u : List ι} {p r : ι → F} {x y : F} :
    Path p r x (t ++ u) y ↔ ∃ z, Path p r x t z ∧ Path p r z u y := by
  induction t generalizing x with
  | nil => simp [Path]
  | cons i t ih =>
    rw [List.cons_append, Path, ih]
    constructor
    · rintro ⟨hi, z, ht, hu⟩
      exact ⟨z, by rw [Path]; exact ⟨hi, ht⟩, hu⟩
    · rintro ⟨z, ht, hu⟩
      rw [Path] at ht
      exact ⟨ht.1, z, ht.2, hu⟩

/-- Endpoint functions outside a list have no effect on its path. -/
theorem path_congr {t : List ι} {p r p' r' : ι → F} {x y : F} (h : Path p r x t y)
    (hp : ∀ i ∈ t, p' i = p i) (hr : ∀ i ∈ t, r' i = r i) : Path p' r' x t y := by
  induction t generalizing x with
  | nil => simpa [Path] using h
  | cons i t ih =>
    rw [Path] at h
    rw [Path, hp i List.mem_cons_self, hr i List.mem_cons_self]
    exact ⟨h.1, ih h.2 (fun j hj => hp j (List.mem_cons_of_mem i hj))
      (fun j hj => hr j (List.mem_cons_of_mem i hj))⟩

/-- Change the final endpoint of a path without changing any earlier edge. -/
theorem path_shorten {t : List ι} {a : ι} {p r p' r' : ι → F} {x y z : F}
    (h : Path p r x (t ++ [a]) y) (ha : a ∉ t) (hp : ∀ i, p' i = p i)
    (hr : ∀ i, i ≠ a → r' i = r i) (he : r' a = z) :
    Path p' r' x (t ++ [a]) z ∧ r a = y := by
  obtain ⟨w, ht, hw⟩ := path_append.mp h
  rw [Path, Path] at hw
  refine ⟨path_append.mpr ⟨w, path_congr ht (fun i _ => hp i)
    (fun i hi => hr i (fun hia => ha (hia ▸ hi))), ?_⟩, hw.2⟩
  rw [Path, Path, hp]
  exact ⟨hw.1, he⟩

/-- Slide the last edge directly after a distinguished earlier edge, splitting
that edge at the new initial endpoint of the moved edge. -/
theorem path_slide {t u : List ι} {a b : ι} {p r p' r' : ι → F} {x y : F}
    (h : Path p r x (t ++ a :: (u ++ [b])) y) (hn : (t ++ a :: (u ++ [b])).Nodup)
    (hp : ∀ i, i ≠ b → p' i = p i) (hr : ∀ i, i ≠ a → i ≠ b → r' i = r i)
    (hm : r' a = p' b) (he : r' b = r a) :
    Path p' r' x (t ++ a :: b :: u) (p b) ∧ r b = y := by
  obtain ⟨w, ht, haw⟩ := path_append.mp h
  rw [Path] at haw
  obtain ⟨v, hu, hb⟩ := path_append.mp haw.2
  rw [Path, Path] at hb
  have hta (i : ι) (hi : i ∈ t) : i ≠ a :=
    List.disjoint_iff_ne.mp hn.disjoint i hi a List.mem_cons_self
  have htb (i : ι) (hi : i ∈ t) : i ≠ b :=
    List.disjoint_iff_ne.mp hn.disjoint i hi b (by simp)
  obtain ⟨hna, hnu⟩ := List.nodup_cons.mp hn.of_append_right
  have hab : a ≠ b := fun h => hna (by simp [h])
  have hua (i : ι) (hi : i ∈ u) : i ≠ a :=
    fun h => hna (List.mem_append.mpr (Or.inl (h ▸ hi)))
  have hub (i : ι) (hi : i ∈ u) : i ≠ b :=
    List.disjoint_iff_ne.mp hnu.disjoint i hi b (by simp)
  refine ⟨path_append.mpr ⟨w, path_congr ht (fun i hi => hp i (htb i hi))
    (fun i hi => hr i (hta i hi) (htb i hi)), ?_⟩, hb.2⟩
  rw [Path, Path, hp a hab, hm, he, hb.1]
  exact ⟨haw.1, rfl, path_congr hu (fun i hi => hp i (hub i hi))
    (fun i hi => hr i (hua i hi) (hub i hi))⟩

/-- Reverse the order and interchange the initial and final endpoints. -/
theorem path_reverse {t : List ι} {p r : ι → F} {x y : F} (h : Path p r x t y) :
    Path r p y t.reverse x := by
  induction t generalizing x with
  | nil =>
    rw [Path] at h
    rw [List.reverse_nil, Path]
    exact h.symm
  | cons i t ih =>
    rw [Path] at h
    rw [List.reverse_cons]
    refine path_append.mpr ⟨r i, ih h.2, ?_⟩
    rw [Path, Path]
    exact ⟨rfl, h.1⟩

end IET.Endpoint

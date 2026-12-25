module

public import GIReduce.Table.Fixed.Gather

@[expose] public section

/-!
# Tabulating all parent pairs and translating completed answers
-/

namespace GI.Tables.Fixed

open GI.Faithful

variable {G H : Type} [Group G] [Group H] {s d n : ℕ}

def shift (u : H) (a : Answer H) : Answer H :=
  a.map fun z => ⟨z.generators, z.rep * u⟩

theorem shift_iff (u : H) (a : Answer H) (g : H) :
    g ∈ (GeneratorCoset.interpret (shift u a)).solutions ↔
      g * u⁻¹ ∈ (GeneratorCoset.interpret a).solutions := by
  cases a with
  | none => rfl
  | some z =>
    change g ∈ RightSet _ (z.rep * u) ↔ g * u⁻¹ ∈ RightSet _ z.rep
    rw [mem_rightSet, mem_rightSet, mul_inv_rev, mul_assoc]

theorem shift_exact (u : H) (a : Answer H) :
    (GeneratorCoset.interpret (shift u a)).solutions =
      (fun g => g * u) '' (GeneratorCoset.interpret a).solutions := by
  ext g
  rw [shift_iff]
  exact ⟨fun h => ⟨_, h, inv_mul_cancel_right _ _⟩, by
    rintro ⟨z, hz, rfl⟩
    rwa [mul_inv_cancel_right]⟩

theorem shift_compact (u : H) {a : Answer H} (h : Compact s a) : Compact s (shift u a) := by
  intro z hz
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hz
  exact h y hy

variable {R : Numbered d s G} {r : Rates} {t : Tables.Input G}
    (call : Fin n → Fin n → Cmd R r t (Answer H))

def matrix : Cmd R r t (Cells H n) :=
  (Collect.fill none (fun ij => call ij.1 ij.2) (Layer.pairs n)).bind fun a =>
    .done (fun i j => a (i,j))

variable (f : Replies R r t)

omit [Group H] in
theorem matrix_apply (i j : Fin n) : (matrix call).run f i j = (call i j).run f := by
  rw [matrix, Query.run_bind, Query.run, Collect.at_index _ _ _ _ (Layer.pairs_mem i j)]

omit [Group H] in
theorem matrix_valid (h : Valid f (matrix call)) (i j : Fin n) : Valid f (call i j) := by
  rw [Valid, matrix, Query.requests_bind, Query.requests, List.append_nil, Collect.requests] at h
  exact fun q hq => h q (List.mem_flatMap.mpr ⟨(i,j), Layer.pairs_mem i j, hq⟩)

theorem matrix_exact (T : Table H (Fin n))
    (hc : ∀ i j, Valid f (call i j) → Exact ((call i j).run f) (T i j))
    (h : Valid f (matrix call)) : entries ((matrix call).run f) = T := by
  funext i j
  rw [entries, matrix_apply]
  exact hc i j (matrix_valid call f h i j)

omit [Group H] in
theorem matrix_compact (hc : ∀ i j, Compact s ((call i j).run f)) :
    SmallCells s ((matrix call).run f) := by
  intro i j
  rw [matrix_apply]
  exact hc _ _

omit [Group H] in
theorem matrix_within {b : Query.Limits}
    (hc : ∀ i j, Query.Within (fun q => q.val.measure R) f (call i j) b) :
    Query.Within (fun q => q.val.measure R) f (matrix call)
      ⟨n ^ 2 * b.work, n ^ 2 * b.calls, b.bits⟩ := by
  have h := Collect.within none (fun ij => call ij.1 ij.2) f (Layer.pairs n)
    (size := fun q => q.val.measure R) (b := b) (fun ij _ => hc _ _)
  rw [Layer.pairs_length] at h
  rw [matrix, Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero,
    Query.requests_bind, Query.requests, List.append_nil]
  exact h

end GI.Tables.Fixed

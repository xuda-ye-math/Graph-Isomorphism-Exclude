module

public import GIReduce.Bound.LogSquared.HJ.Query

@[expose] public section

/-!
# From a canonical left coset to the stored right coset

A successful reply stores the generator list unchanged. Its representative
is the inverse of the shifted witness. The identity preceding the generators
in the wire value is part of the external encoding only.
-/

namespace GI.Faithful.Window.HJ

open Cited
open scoped Pointwise

variable (q : Task)

def wire : q.Reply → Val
  | none => .list []
  | some z => .list [encPerm (q.shift⁻¹ * z.rep⁻¹), encGroup z.generators]

def readout (v : Val) : Prop :=
  ∃ r : q.Reply, v = wire q r ∧ q.Valid r ∧
    ∀ z, r = some z → z.generators.length ≤ q.n^2

theorem transport {s : List (Perm q.n)} (hs : Prepared q s) {v : Val}
    (hv : canonical v (answers s (src q) (tgt q))) : readout q v := by
  rcases hv with ⟨rfl, he⟩ | ⟨x, gs, rfl, hlen, hcos⟩
  · refine ⟨none, rfl, ⟨fun g => ?_, by simp⟩, by simp⟩
    rw [← unshift q hs, he]
    exact iff_of_false id id
  have he : (Equiv.refl (Fin q.n)).permCongrHom '' answers s (src q) (tgt q) =
      answers s (src q) (tgt q) := by
    have h : ⇑(Equiv.refl (Fin q.n)).permCongrHom = id := by
      funext g
      apply Equiv.ext
      intro i
      rfl
    rw [h, Set.image_id]
  rw [he] at hcos
  refine ⟨some ⟨gs, (q.shift * x)⁻¹⟩, ?_, ⟨fun g => ?_, ?_⟩, ?_⟩
  · simp [wire]
  · rw [← unshift q hs, hcos, Set.mem_smul_set_iff_inv_smul_mem]
    change g⁻¹ ∈ RightSet (gens gs) (q.shift * x)⁻¹ ↔ x⁻¹ * (q.shift⁻¹ * g) ∈ gens gs
    rw [mem_rightSet, inv_inv, ← Subgroup.inv_mem_iff, mul_inv_rev,
      mul_inv_rev, inv_inv, mul_assoc]
  · rintro z hz
    cases hz
    exact hlen.trans (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega))
  · rintro z hz
    cases hz
    exact hlen

theorem success_iff (v : Val) (hv : readout q v) :
    v ≠ Val.list [] ↔ ∃ g, q.shift⁻¹ * g ∈ listGroup q.gens ∧ q.Matches g := by
  obtain ⟨r, rfl, h, _⟩ := hv
  simp_rw [← h.1]
  cases r with
  | none => simp [wire, GeneratorCoset.interpret, CosetAnswer.solutions]
  | some z =>
    refine ⟨fun _ => ⟨z.rep⁻¹, ?_⟩, by simp [wire]⟩
    rw [inv_inv]
    exact mem_rightSet_self _ _

end GI.Faithful.Window.HJ

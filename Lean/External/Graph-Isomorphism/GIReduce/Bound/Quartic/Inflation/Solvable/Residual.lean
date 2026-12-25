module

public import GIReduce.Bound.Solvable.Characteristic

@[expose] public section

/-!
# Ordered chart coordinates from permutation lifts

Removing one pivot from a vector leaves a vector in the span of the
remaining handles. Its lift is updated by a group operation on the
cover. Only membership in the lower slice and the remaining generators
is needed for the next coefficient.
-/

namespace GI.Faithful.Layer

namespace Suffix

variable {X K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (s : Suffix X K V) (l : List X) (z : V)

def remaining : ℕ → V
  | 0 => z
  | i+1 =>
    if h : i < l.length then
      remaining i - s.read l i z • s.row l[i]
    else remaining i

theorem remaining_step (i : ℕ) (hi : i < l.length) :
    s.remaining l z (i+1) = s.remaining l z i - s.read l i z • s.row l[i] := by
  rw [remaining, dite_eq_left hi]

theorem read_remaining (i k : ℕ) (hi : i ≤ l.length) :
    s.read (l.drop i) k (s.remaining l z i) = s.read l (i+k) z := by
  induction i generalizing k with
  | zero => simp [remaining]
  | succ i ih =>
    have hl := Nat.lt_of_succ_le hi
    have hx := ih 0 hl.le
    rw [Nat.add_zero, List.drop_eq_getElem_cons hl, read] at hx
    have hk := ih (k+1) hl.le
    rw [List.drop_eq_getElem_cons hl, read, hx] at hk
    rw [s.remaining_step l z i hl, Nat.succ_add, ← Nat.add_succ]
    exact hk

theorem pivot_remaining (i : ℕ) (hi : i < l.length) :
    s.pivot l[i] (l.drop (i+1)) (s.remaining l z i) = s.read l i z := by
  have h := s.read_remaining l z i 0 hi.le
  rwa [Nat.add_zero, List.drop_eq_getElem_cons hi, read] at h

theorem remaining_mem (hz : z ∈ s.space l) (i : ℕ) (hi : i ≤ l.length) :
    s.remaining l z i ∈ s.space (l.drop i) := by
  induction i with
  | zero => simpa [remaining] using hz
  | succ i ih =>
    have hl := Nat.lt_of_succ_le hi
    have hx := ih hl.le
    rw [List.drop_eq_getElem_cons hl] at hx
    rw [s.remaining_step l z i hl, ← s.pivot_remaining l z i hl]
    exact s.tail _ _ hx

end Suffix

namespace Slice

open scoped IsMulCommutative

variable {d : ℕ} {J : TopBase d} (B U : Slice J) [B.VectorLayer U]

abbrev chartRows := B.suffix U (B.characteristic U)

abbrev coordinate (z : Additive (B.factor U)) (i : ℕ) :=
  (B.chartRows U).read U.handles i z

theorem project_sub (x : U.group) (z : Additive (B.factor U))
    (g : J.cover.group) (hg : B.cover.project g = z.toMul.val) (j : ℕ) :
    B.cover.project (g * (x.val ^ j)⁻¹) =
      (z - (j : ZMod (B.characteristic U)) • (B.chartRows U).row x).toMul.val := by
  rw [Nat.cast_smul_eq_nsmul, toMul_sub, toMul_nsmul, div_eq_mul_inv, map_mul, map_inv,
    map_pow, hg]
  rfl

def remainderLift (g : J.cover.group) (z : Additive (B.factor U)) : ℕ → J.cover.group
  | 0 => g
  | i+1 =>
    if h : i < U.handles.length then
      remainderLift g z i * (U.handles[i].val ^ (B.coordinate U z i).val)⁻¹
    else remainderLift g z i

theorem remainderLift_step (g : J.cover.group) (z : Additive (B.factor U))
    (i : ℕ) (hi : i < U.handles.length) :
    B.remainderLift U g z (i+1) =
      B.remainderLift U g z i * (U.handles[i].val ^ (B.coordinate U z i).val)⁻¹ := by
  rw [remainderLift, dite_eq_left hi]

theorem project_remainder (g : J.cover.group) (z : Additive (B.factor U))
    (hg : B.cover.project g = z.toMul.val) (i : ℕ) (hi : i ≤ U.handles.length) :
    B.cover.project (B.remainderLift U g z i) =
      ((B.chartRows U).remaining U.handles z i).toMul.val := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := Nat.lt_of_succ_le hi
    rw [B.remainderLift_step U g z i hl, Suffix.remaining_step _ _ _ i hl,
      B.project_sub U U.handles[i] _ _ (ih hl.le), ZMod.natCast_zmod_val]

theorem mem_tail (l : List U.group) (z : Additive (B.factor U))
    (g : J.cover.group) (hg : B.cover.project g = z.toMul.val) :
    g ∈ listGroup (l.map U.group.subtype ++ B.gens) ↔ z ∈ (B.chartRows U).space l := by
  rw [← (B.chartRows U).correct l z, ← J.domain.member_iff]
  change B.upstairs (l.map U.group.subtype) g ↔
    B.projected (l.map U.group.subtype) z.toMul.val
  rw [B.upstairs_iff, B.projected_iff, hg]

theorem pivot_test (x : U.group) (l : List U.group) (z : Additive (B.factor U))
    (hz : z ∈ (B.chartRows U).space (x :: l))
    (g : J.cover.group) (hg : B.cover.project g = z.toMul.val)
    (j : Fin (B.characteristic U)) :
    let H := listGroup (l.map U.group.subtype ++ B.gens)
    (g * (x.val ^ j.val)⁻¹ ∈ H ∧ (x.val ∈ H → j.val = 0)) ↔
      j.val = ((B.chartRows U).pivot x l z).val := by
  let s := B.chartRows U
  dsimp only
  rw [B.mem_tail U l _ _ (B.project_sub U x z g hg j.val),
    B.mem_tail U l (s.row x) x.val rfl]
  constructor
  · rintro ⟨hj,h0⟩
    have h := s.pivot_eq x l hz hj (fun ha => by rw [h0 ha, Nat.cast_zero])
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  · intro h
    rw [h, ZMod.natCast_zmod_val]
    exact ⟨s.tail x l hz, fun ha => by rw [s.pivot_zero x l ha, ZMod.val_zero]⟩

theorem coordinate_test (z : Additive (B.factor U)) (g : J.cover.group)
    (hg : B.cover.project g = z.toMul.val) (i : Fin U.handles.length)
    (j : Fin (B.characteristic U)) :
    let H := listGroup ((U.handles.drop (i.val+1)).map U.group.subtype ++ B.gens)
    let x := (U.handles.get i).val
    (B.remainderLift U g z i.val * (x ^ j.val)⁻¹ ∈ H ∧ (x ∈ H → j.val = 0)) ↔
      j.val = (B.coordinate U z i.val).val := by
  let s := B.chartRows U
  have h := s.remaining_mem U.handles z
    ((B.suffix_spans U _).ge Submodule.mem_top) i.val i.isLt.le
  rw [List.drop_eq_getElem_cons i.isLt] at h
  have he := B.pivot_test U _ _ _ h _ (B.project_remainder U g z hg i.val i.isLt.le) j
  rw [s.pivot_remaining U.handles z i.val i.isLt] at he
  exact he

end Slice

end GI.Faithful.Layer

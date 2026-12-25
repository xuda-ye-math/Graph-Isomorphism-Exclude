module

public import GIReduce.Bound.Quartic.Inflation.Solvable.Residual
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Next

@[expose] public section

/-!
# Elementary interval coordinates in the ambient cover

The suffix identities apply to the exact generator order returned
by normal closure. As for a solvable layer, a position already
spanned by its tail always has coefficient zero.
-/

namespace GI.Vector.Affine.Frame.Chief.Elementary

open GI.Faithful.Layer
open scoped IsMulCommutative

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : Frame.{0,0} p P d} {B : N.NormalNode} (e : Elementary N B)

abbrev coordinate (z : e.V) (i : ℕ) := e.suffix.read e.handles i z

theorem project_sub (x : e.upper.group) (z : Additive (e.M))
    (g : N.G) (hg : proj (B := B) g = z.toMul.val) (j : ℕ) :
    proj (B := B) (g * (x.val ^ j)⁻¹) =
      (z - (j : ZMod (e.q)) • (e.suffix).row x).toMul.val := by
  rw [Nat.cast_smul_eq_nsmul, toMul_sub, toMul_nsmul, div_eq_mul_inv, map_mul, map_inv,
    map_pow, hg]
  rfl

def remainderLift (g : N.G) (z : Additive (e.M)) : ℕ → N.G
  | 0 => g
  | i+1 =>
    if h : i < e.handles.length then
      remainderLift g z i * (e.handles[i].val ^ (e.coordinate z i).val)⁻¹
    else remainderLift g z i

theorem remainderLift_step (g : N.G) (z : Additive (e.M))
    (i : ℕ) (hi : i < e.handles.length) :
    e.remainderLift g z (i+1) =
      e.remainderLift g z i * (e.handles[i].val ^ (e.coordinate z i).val)⁻¹ := by
  rw [remainderLift, dite_eq_left hi]

theorem project_remainder (g : N.G) (z : Additive (e.M))
    (hg : proj (B := B) g = z.toMul.val) (i : ℕ) (hi : i ≤ e.handles.length) :
    proj (B := B) (e.remainderLift g z i) =
      ((e.suffix).remaining e.handles z i).toMul.val := by
  induction i with
  | zero => exact hg
  | succ i ih =>
    have hl := Nat.lt_of_succ_le hi
    rw [e.remainderLift_step g z i hl, Suffix.remaining_step _ _ _ i hl,
      e.project_sub e.handles[i] _ _ (ih hl.le), ZMod.natCast_zmod_val]

theorem mem_tail (l : List e.upper.group) (z : Additive (e.M))
    (g : N.G) (hg : proj (B := B) g = z.toMul.val) :
    g ∈ listGroup (l.map e.upper.group.subtype ++ B.gens) ↔ z ∈ (e.suffix).space l := by
  rw [← (e.suffix).correct l z, ← N.domain.member_iff]
  change upstairs N B (l.map e.upper.group.subtype) g ↔
    projected N B (l.map e.upper.group.subtype) z.toMul.val
  rw [upstairs_iff, projected_iff, hg]

theorem pivot_test (x : e.upper.group) (l : List e.upper.group) (z : Additive (e.M))
    (hz : z ∈ (e.suffix).space (x :: l))
    (g : N.G) (hg : proj (B := B) g = z.toMul.val)
    (j : Fin (e.q)) :
    let H := listGroup (l.map e.upper.group.subtype ++ B.gens)
    (g * (x.val ^ j.val)⁻¹ ∈ H ∧ (x.val ∈ H → j.val = 0)) ↔
      j.val = ((e.suffix).pivot x l z).val := by
  let s := e.suffix
  dsimp only
  rw [e.mem_tail l _ _ (e.project_sub x z g hg j.val),
    e.mem_tail l (s.row x) x.val rfl]
  constructor
  · rintro ⟨hj,h0⟩
    have h := s.pivot_eq x l hz hj (fun ha => by rw [h0 ha, Nat.cast_zero])
    rw [h, ZMod.val_natCast, Nat.mod_eq_of_lt j.isLt]
  · intro h
    rw [h, ZMod.natCast_zmod_val]
    exact ⟨s.tail x l hz, fun ha => by rw [s.pivot_zero x l ha, ZMod.val_zero]⟩

theorem coordinate_test (z : Additive (e.M)) (g : N.G)
    (hg : proj (B := B) g = z.toMul.val) (i : Fin e.handles.length)
    (j : Fin (e.q)) :
    let H := listGroup ((e.handles.drop (i.val+1)).map e.upper.group.subtype ++ B.gens)
    let x := (e.handles.get i).val
    (e.remainderLift g z i.val * (x ^ j.val)⁻¹ ∈ H ∧ (x ∈ H → j.val = 0)) ↔
      j.val = (e.coordinate z i.val).val := by
  let s := e.suffix
  have h := s.remaining_mem e.handles z
    ((e.spans).ge Submodule.mem_top) i.val i.isLt.le
  rw [List.drop_eq_getElem_cons i.isLt] at h
  have he := e.pivot_test _ _ _ h _ (e.project_remainder g z hg i.val i.isLt.le) j
  rw [s.pivot_remaining e.handles z i.val i.isLt] at he
  exact he

end GI.Vector.Affine.Frame.Chief.Elementary

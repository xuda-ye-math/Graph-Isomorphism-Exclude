module

public import GIMachine.Quartic.Solvable.Blocks.Interface
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Read
public import GIMachine.First.Quartic.Projection.Inflation.Affine.Access
public import GIMachine.First.Atom.Pointwise.Points

@[expose] public section

/-!
# Reading and summing primitive summands

Every input matrix has exactly one row for each spanning vector. Its
field count is therefore fixed even when coefficients have different
unary lengths.  For any ordered list of labels we concatenate the
matrices in that order and run the same echelon algorithm as the cut.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

open GI.RAM.Quartic

namespace Labels

variable (L : Labels)

theorem length : L.xs.length = L.k := by
  simpa only [List.length_map,List.length_finRange] using congrArg List.length L.order

theorem get (i : Fin L.xs.length) : (L.e (L.xs.get i)).val = i.val := by
  have h : i.val < (L.xs.map L.e).length := by simpa only [List.length_map] using i.isLt
  have he : ((L.xs.map L.e)[i.val]'h).val = i.val := by
    simp only [L.order,List.getElem_finRange,Fin.val_cast]
  rw [List.getElem_map] at he
  exact he

def pos (x : Label L.B) : Fin L.xs.length := (L.e x).cast L.length.symm

theorem get_pos (x : Label L.B) : L.xs.get (L.pos x) = x :=
  L.e.injective (Fin.ext (L.get (L.pos x)))

def image (x : Label L.B) := L.F.rows (L.F.N.partRows x)

theorem rows_eq : L.rows = Codec.nat.put L.xs.length ++ L.xs.flatMap L.image := by
  let f := fun x : Label L.B => (L.F.N.partRows x).map L.F.values
  change Codec.nat.put (L.xs.map f).length ++ (L.xs.map f).flatMap Codec.nat.list.list.put = _
  rw [List.length_map,List.flatMap_map]
  rfl

theorem skip (x : Label L.B) (u : Bits) (k : ℕ) :
    afterFields (L.image x ++ u) (L.F.stride + k) = afterFields u k := by
  let l := L.F.N.partRows x
  have he : l.length = L.F.N.coords.gens.length := List.length_map _
  have hw : L.image x = Codec.nat.put l.length ++ l.flatMap L.F.row :=
    Coeff.matrix_eq l L.F.N.coords.tests (fun x c => c x)
  rw [hw,List.append_assoc,Frame.stride,← he,Nat.succ_add,Restrict.after_succ,L.F.skipRows]

theorem read (x : Label L.B) :
    let tail := afterFields L.rows ((L.e x).val * L.F.stride + 1)
    Restrict.before tail (afterFields tail L.F.stride) = L.image x := by
  obtain ⟨u,he⟩ := Affine.suffixAt L.xs L.image L.skip (L.pos x)
  rw [L.get_pos] at he
  have hs : afterFields (L.image x ++ u) L.F.stride = u := L.skip _ _ 0
  dsimp only
  change Restrict.before (afterFields L.rows ((L.pos x).val * L.F.stride + 1))
    (afterFields (afterFields L.rows ((L.pos x).val * L.F.stride + 1)) L.F.stride) = _
  rw [L.rows_eq,Restrict.after_succ,he,hs,Restrict.before_append]

end Labels

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)
include h

theorem image (x : ∀ a, Label (L a).B) (hx : Num Γ (fun a => ((L a).e (x a)).val)) :
    Word Γ (fun a => (L a).image (x a)) := by
  have ht := h.rows.afterFields ((hx.mul h.data.stride).add (Num.const Γ 1))
  exact (Restrict.before_word ht (ht.afterFields h.data.stride)).congr
    (fun a => (L a).read (x a))

theorem bodies (x : ∀ a, Label (L a).B) (hx : Num Γ (fun a => ((L a).e (x a)).val)) :
    Word Γ (fun a => ((L a).F.N.partRows (x a)).flatMap (L a).F.row) := by
  apply ((h.image x hx).afterFields (Num.const Γ 1)).congr
  intro a
  have hw : (L a).image (x a) = Codec.nat.put ((L a).F.N.partRows (x a)).length ++
      ((L a).F.N.partRows (x a)).flatMap (L a).F.row :=
    Coeff.matrix_eq _ (L a).F.N.coords.tests (fun y c => c y)
  rw [hw,Restrict.after_one]

theorem sum (s : ∀ a, List (Label (L a).B))
    (hs : Word Γ (fun a => Codec.nat.list.put ((s a).map fun x => ((L a).e x).val))) :
    Word Γ (fun a => (L a).F.rows ((L a).F.N.partSum (s a))) := by
  let n := fun a => (s a).length
  have hn : Num Γ n := (Restrict.count_num hs).congr (fun _ => List.length_map _)
  have hi : Num (Γ.bindFin n) (fun z => ((L z.1).e ((s z.1).get z.2)).val) := by
    apply (((Atom.Pointwise.payload hs).liftFin n).field (Num.finIndex Γ n)).congr
    intro z
    rw [field_fields _ _ (by rw [List.length_map]; exact z.2.isLt),List.getElem_map]
    rfl
  have hb := (h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)).bodies
    (fun z => (s z.1).get z.2) hi
  have hf := Restrict.flatMap_word (l := s)
    (f := fun a x => ((L a).F.N.partRows x).flatMap (L a).F.row) hn hb
  apply Elimination.echelon (p := fun a => (L a).F.p) (V := fun a => (L a).F.N.V)
    (fun a => (L a).F.N.coords.tests) (fun a => (s a).flatMap (L a).F.N.partRows)
    h.data.prime h.data.width
  apply ((hn.mul h.data.span).put.append hf).congr
  intro a
  let l := (s a).flatMap (L a).F.N.partRows
  have hw : (L a).F.rows l = Codec.nat.put l.length ++ l.flatMap (L a).F.row :=
    Coeff.matrix_eq l (L a).F.N.coords.tests (fun y c => c y)
  have he : l.length = n a * (L a).F.N.coords.gens.length := by
    dsimp only [l,n]
    induction s a with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,
        Dispatch.Frame.partRows,List.length_map,Nat.add_comm]
  change _ = (L a).F.rows l
  rw [hw,he,List.flatMap_assoc]

end Input

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks

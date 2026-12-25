module

public import GIMachine.Quartic.Solvable.Blocks.Kernel
public import GIMachine.Quartic.Solvable.Blocks.Rows

@[expose] public section

/-!
# Materializing every block in source order

The output family contains one matrix for each source label. For a given
occurrence we select all labels with the same parent, concatenate their
action matrices and echelonize the result.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

namespace Labels

variable (L : Labels)

def members (y : L.Y) := L.xs.filter fun x => decide (Quotient.mk L.R x = y)

def family := Codec.nat.list.list.list.put
  (List.ofFn fun i => (L.F.N.blockRows L.xs (L.ys.get i)).map L.F.values)

theorem parent_get (i : Fin L.xs.length) :
    L.parent (L.e (L.xs.get i)) = (L.number (Quotient.mk L.R (L.xs.get i))).val := by
  rw [parent,Equiv.symm_apply_apply]

def source (i : Fin L.ys.length) : Fin L.xs.length := i.cast (List.length_map _)

theorem class_get (i : Fin L.ys.length) :
    L.parent (L.e (L.xs.get (L.source i))) = (L.number (L.ys.get i)).val := by
  rw [L.parent_get]
  have hi : i.val < (L.xs.map (Quotient.mk L.R)).length := i.isLt
  change _ = (L.number ((L.xs.map (Quotient.mk L.R))[i.val]'hi)).val
  rw [List.getElem_map]
  rfl

theorem flag (i : Fin L.xs.length) (y : L.Y) :
    (if L.parent (L.e (L.xs.get i)) = (L.number y).val then 1 else 0 : ℕ) =
      (if decide (Quotient.mk L.R (L.xs.get i) = y) then 1 else 0) := by
  have he : L.parent (L.e (L.xs.get i)) = (L.number y).val ↔
      decide (Quotient.mk L.R (L.xs.get i) = y) = true := by
    rw [L.parent_get,decide_eq_true_eq]
    exact ⟨fun h => L.number.injective (Fin.ext h),fun h => congrArg (fun x => (L.number x).val) h⟩
  exact if_congr he rfl rfl

theorem family_eq :
    Codec.nat.put L.ys.length ++ (List.ofFn fun j =>
      L.F.rows (L.F.N.blockRows L.xs (L.ys.get j))).flatten = L.family := by
  let f := fun i => (L.F.N.blockRows L.xs (L.ys.get i)).map L.F.values
  change _ = Codec.nat.put (List.ofFn f).length ++ (List.ofFn f).flatMap Codec.nat.list.list.put
  rw [List.length_ofFn,List.flatMap_def,List.map_ofFn]
  rfl

end Labels

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)
include h

theorem domain : Num Γ (fun a => (L a).xs.length) :=
  h.size.congr (fun a => (L a).length.symm)

theorem members (y : ∀ a, (L a).Y) (hy : Num Γ (fun a => ((L a).number (y a)).val)) :
    Word Γ (fun a => Codec.nat.list.put
      (((L a).members (y a)).map fun x => ((L a).e x).val)) := by
  let n := fun a => (L a).xs.length
  let i := fun z : Σ a, Fin (n a) => (L z.1).e ((L z.1).xs.get z.2)
  have hi : Num (Γ.bindFin n) (fun z => (i z).val) :=
    (Num.finIndex Γ n).congr (fun z => ((L z.1).get z.2).symm)
  have hp := (h.parent.liftFin n).read (i := i) hi
  have he := hp.iteEq (hy.liftFin n) (Num.const _ 1) (Num.const _ 0)
  apply (Atom.Pointwise.select (l := fun a => (L a).xs)
    (fun a x => decide (Quotient.mk (L a).R x = y a))
    (fun a x => Codec.nat.put ((L a).e x).val) h.domain (he.congr ?_) hi.put).congr
  · intro a
    simp only [Labels.members,Codec.list,List.length_map,List.flatMap_map]
  · exact fun z => (L z.1).flag z.2 (y z.1)

theorem block (y : ∀ a, (L a).Y) (hy : Num Γ (fun a => ((L a).number (y a)).val)) :
    Word Γ (fun a => (L a).F.rows ((L a).F.N.blockRows (L a).xs (y a))) :=
  h.sum (fun a => (L a).members (y a)) (h.members y hy)

theorem family : Word Γ (fun a => (L a).family) := by
  let n := fun a => (L a).ys.length
  let i := fun z : Σ a, Fin (n a) => (L z.1).e ((L z.1).xs.get ((L z.1).source z.2))
  have hn : Num Γ n := h.domain.congr (fun _ => (List.length_map _).symm)
  have hi : Num (Γ.bindFin n) (fun z => (i z).val) :=
    (Num.finIndex Γ n).congr (fun z => ((L z.1).get ((L z.1).source z.2)).symm)
  have hp := (h.parent.liftFin n).read (i := i) hi
  have hb := (h.pull (Δ := Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)).block
    (fun z => (L z.1).ys.get z.2) (hp.congr fun z => (L z.1).class_get z.2)
  apply (hn.put.append (Word.tabulateFin hn
    (f := fun a j => (L a).F.rows ((L a).F.N.blockRows (L a).xs ((L a).ys.get j))) hb)).congr
  exact fun a => (L a).family_eq

end Input

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks

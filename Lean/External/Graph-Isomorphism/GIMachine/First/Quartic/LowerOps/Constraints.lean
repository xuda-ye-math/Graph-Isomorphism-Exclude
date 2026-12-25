module

public import GIMachine.First.Quartic.LowerOps.Align
public import GIMachine.First.Atom.Lift.Result
public import GIReduce.Table.Fixed.Prepare

@[expose] public section

/-!
# Constructing the constraints of one trial

The target is recovered in the original row action by lifting its
faithful column through the ambient generators. The machine computes
both exact transporters and the inverse shift of the selected old cell.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables GI.Faithful
open Affine.Transversal (Job)

def conditions (z : Job) (a : Fin z.p.count) (u : z.H) (i j : z.L.Index) :=
  letI := z.A.membership z.S
  z.p.constraints z.S z.L a z.c u i j

variable {α : Type} {Γ : Context α} {z : α → Job}

theorem triple {x y t : ∀ i, Answer (z i).H}
    (hx : Word Γ (fun i => answer (z i) (x i)))
    (hy : Word Γ (fun i => answer (z i) (y i)))
    (ht : Word Γ (fun i => answer (z i) (t i))) :
    Word Γ (fun i => answers (z i) [x i, y i, t i]) :=
  (Num.const Γ 3).put.append (hx.append (hy.append (ht.append (Word.const Γ []))))

namespace Data

variable (h : Data Γ z) {u : ∀ k, (z k).H} {a : ∀ k, Fin (z k).p.count}
    {i j : ∀ k, (z k).L.Index}
include h

theorem restore (hu : Scan.Table Γ (fun k => (z k).v (u k))) :
    Scan.Table Γ (fun k => (z k).ρ.toPerm (u k)) := by
  have list := Atom.Lift.transfer (fun k => (z k).v) (fun k => (z k).ρ.toPerm)
    (fun k => (z k).S.base.injective) (fun k => (z k).gens) (fun k => [u k])
    (fun k => (z k).S.base.generated) h.size h.rows
    (Affine.Transversal.left h.toData h.ambient)
    (Affine.Transversal.right h.toData h.ambient)
    ((Num.const Γ 1).put.append (Word.append hu (Word.const Γ [])))
  exact list.get h.rows (i := fun _ => ⟨0, Nat.lt_succ_self 0⟩) (Num.const Γ 0)

theorem act {x : ∀ k, Fin (z k).n}
    (hu : Scan.Table Γ (fun k => (z k).ρ.toPerm (u k)))
    (hx : Num Γ (fun k => (x k).val)) :
    Num Γ (fun k => ((z k).ρ.act (x k) (u k)).val) :=
  ((hu.inv h.rows).apply (j := x) hx).congr (fun k =>
    congrArg Fin.val ((z k).ρ.inv_toPerm_apply (u k) (x k)))

theorem row (ha : Num Γ (fun k => (a k).val)) (hi : Num Γ (fun k => (i k).val)) :
    Num Γ (fun k => ((z k).p.row (z k).L (a k) (i k)).val) :=
  h.act (u := fun k => (z k).L.atIndex (i k)) (x := fun k => (z k).p.child (a k))
    (Affine.Transversal.entry h.toData h.lifts (i := i) hi).right (h.child (j := a) ha)

theorem moved (ha : Num Γ (fun k => (a k).val))
    (hu : Scan.Table Γ (fun k => (z k).v (u k)))
    (hi : Num Γ (fun k => (i k).val)) (hj : Num Γ (fun k => (j k).val)) :
    Word Γ (fun k => answer (z k) (Fixed.shift (u k)⁻¹
      ((z k).c ((z k).p.row (z k).L (a k) (i k))
        ((z k).ρ.act ((z k).p.row (z k).L (a k) (j k)) (u k))))) := by
  let x := fun k => (z k).p.row (z k).L (a k) (i k)
  let y := fun k => (z k).ρ.act ((z k).p.row (z k).L (a k) (j k)) (u k)
  have hx := h.row (a := a) (i := i) ha hi
  have hy := h.act (u := u) (x := fun k => (z k).p.row (z k).L (a k) (j k))
    (h.restore (u := u) hu) (h.row (a := a) (i := j) ha hj)
  have hinv : Scan.Table Γ (fun k => (z k).v (u k)⁻¹) :=
    Word.congr (hu.inv h.size) (fun k =>
      congrArg (Codec.permutation (z k).s).put (map_inv (z k).v (u k)).symm)
  exact h.shift (u := fun k => (u k)⁻¹) (c := fun k => (z k).c (x k) (y k)) hinv
    (h.cell (a := x) (b := y) hx hy)

theorem constraints (ha : Num Γ (fun k => (a k).val))
    (hu : Scan.Table Γ (fun k => (z k).v (u k)))
    (hi : Num Γ (fun k => (i k).val)) (hj : Num Γ (fun k => (j k).val)) :
    Word Γ (fun k => answers (z k) (conditions (z k) (a k) (u k) (i k) (j k))) := by
  let b := fun k => (z k).p.child (a k)
  let x := fun k => transporter (z k).S.base (z k).ρ (b k) (b k)
  let y := fun k => transporter (z k).S.base (z k).conj (i k) (j k)
  have hb := h.child (j := a) ha
  have hx := transport (fun k => (z k).S.base) (fun k => (z k).ρ)
    (a := b) (b := b) h.size h.rows h.ambient hb hb
  have hy := transport (fun k => (z k).S.base) (fun k => (z k).conj)
    (a := i) (b := j) h.size h.count h.conjColumns hi hj
  exact triple (z := z) (x := fun k => shrink (z k).S.base (x k))
    (y := fun k => shrink (z k).S.base (y k))
    (t := fun k => Fixed.shift (u k)⁻¹ ((z k).c ((z k).p.row (z k).L (a k) (i k))
      ((z k).ρ.act ((z k).p.row (z k).L (a k) (j k)) (u k))))
    (compact (z := z) (c := x) h.size hx) (compact (z := z) (c := y) h.size hy)
    (h.moved (a := a) (i := i) (j := j) (u := u) ha hu hi hj)

end Data

end GI.RAM.First.Quartic.LowerOps

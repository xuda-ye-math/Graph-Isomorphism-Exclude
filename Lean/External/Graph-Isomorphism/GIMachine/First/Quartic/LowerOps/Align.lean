module

public import GIMachine.First.Quartic.LowerOps.Numbering

@[expose] public section

/-!
# Parent action and alignment search

Moving one child from each orbit suffices to determine a column of
the induced action. The paired columns allow the same transporter
machine to select the exact representative used by a successful trial.
-/

namespace GI.RAM.First.Quartic.LowerOps

open Formula GI.Tables GI.Faithful
open Affine.Transversal (Job)

variable {α : Type} {Γ : Context α} {z : α → Job}

theorem representative {t : ∀ a, GeneratorCoset (z a).H}
    (hs : Num Γ (fun a => (z a).s))
    (ht : Word Γ (fun a => answer (z a) (some (t a)))) :
    Scan.Table Γ (fun a => (z a).v (t a).rep) :=
  (Listed.Merge.rep_word hs ht).congr (fun a => Listed.Merge.rep_eq (z a).S.base (t a))

namespace Data

variable (h : Data Γ z)
include h

theorem parentEntry {g : ∀ a, (z a).H} {j : ∀ a, Fin (z a).p.count}
    (hg : Scan.Table Γ (fun a => (z a).ρ.toPerm (g a)))
    (hj : Num Γ (fun a => (j a).val)) :
    Num Γ (fun a => ((z a).p.action.toPerm (g a) (j a)).val) := by
  have ht := hg.apply (j := fun a => (z a).p.child (j a)) (h.child (j := j) hj)
  apply (h.parent (j := fun a => (z a).ρ.toPerm (g a) ((z a).p.child (j a))) ht).congr
  intro a
  rw [RightAction.toPerm_apply, (z a).p.layer.respects, (z a).p.child_parent]
  rfl

theorem parentTable {g : ∀ a, (z a).H}
    (hg : Scan.Table Γ (fun a => (z a).ρ.toPerm (g a))) :
    Scan.Table Γ (fun a => (z a).p.action.toPerm (g a)) :=
  let m := fun a => (z a).p.count
  Scan.table h.parents ((h.liftFin m).parentEntry
    (g := fun b => g b.1) (j := Sigma.snd) (hg.liftFin m) (Num.finIndex Γ m))

theorem parentColumns :
    Scan.Batch Γ (fun a => (z a).gens.map ((z a).v.prod (z a).p.action.toPerm)) := by
  let m := fun a => (z a).gens.length
  apply Affine.Transversal.paired (z := z) (fun a => (z a).p.action) h.toData _ h.parents
  exact Atom.Probe.mapTables (l := fun a => (z a).gens) (fun a => (z a).p.action.toPerm)
    (Affine.Transversal.count h.ambient)
    ((h.liftFin m).parentTable (g := fun b => (z b.1).gens.get b.2)
      (Affine.Transversal.entries h.toData h.ambient).right)

theorem parentHeader :
    Word Γ (fun i => LowerOps.parentHeader (z i)) :=
  h.size.put.append (h.parents.put.append h.parentColumns)

theorem align {a b : ∀ i, Fin (z i).p.count}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => answer (z i)
      (transporter (z i).S.base (z i).p.action (a i) (b i))) :=
  transport (fun i => (z i).S.base) (fun i => (z i).p.action)
    (a := a) (b := b) h.size h.parents h.parentColumns ha hb

theorem alignRep {a b : ∀ i, Fin (z i).p.count}
    {t : ∀ i, GeneratorCoset (z i).H}
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))
    (ht : ∀ i, transporter (z i).S.base (z i).p.action (a i) (b i) = some (t i)) :
    Scan.Table Γ (fun i => (z i).v (t i).rep) :=
  representative (z := z) (t := t) h.size
    ((h.align (a := a) (b := b) ha hb).congr (fun i => congrArg (answer (z i)) (ht i)))

end Data

end GI.RAM.First.Quartic.LowerOps

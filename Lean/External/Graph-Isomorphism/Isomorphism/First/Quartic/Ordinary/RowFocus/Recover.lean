module

public import Isomorphism.First.Quartic.Ordinary.RowFocus.Port
public import GIReduce.Bound.Ordinary.Enlarge.Focus.Recover

@[expose] public section

/-!
# The recovery script after the row matrix

A failed compatibility check returns a negative answer without
using a table. On success the call receives the checked matrix,
and the original cover entries remain available for assembly.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.RowFocus

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {x : α → Port r}
    {G Q B : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n l a : α → ℕ}
    {t : ∀ i, Linked.Input (x i).d (m i) (s i) (k i) (n i) (G i) (Q i)}
    {p : α → GI.Bound.Monomial}

variable {D : ∀ i, (t i).Marked (l i) (a i) (B i)}
    (H : ∀ i, Linked.Input.Marked.Access (t i) (l i) (x i).F (x i).c r (p i) (a i) (B i))
    {M : ∀ i, Fin (k i) → Fin (k i) → Answer (G i)}

theorem recover (tables : TablesAt Γ x) (h : Focus.Data Γ t)
    (hs : TableLocal.Given Γ (fun i => (t i).numbered) (fun i => (D i).fit.split))
    (hw : Word Γ (fun i => matrix (t i) (M i))) :
    Plays Γ (fun i => (x i).log ((D i).recover (x i).T (H i) (M i)))
      (fun i => QuarticJoined.reply (t i).coverNumbered
        ((x i).output ((D i).recover (x i).T (H i) (M i)))) := by
  let L := fun i => Linked.Input.clipped (M i) (m i)
  let P := fun i => (t i).passes (L i) = true
  have hm : Word Γ (fun i => matrix (t i) (L i)) := (h.cells hw).clipped.encoded
  apply Plays.cases (P := P) (h.passes hm)
  · let e := @Subtype.val α P
    let z := fun i : Subtype P => (t (e i)).table (L (e i)) i.property
    let ready := fun i : Subtype P =>
      (D (e i)).admissible (H (e i)) (L (e i)) i.property
    let y := fun i : Subtype P => (x (e i)).output (Table.Local.run (x (e i)).T (ready i))
    have call := TablesAt.apply (tables.reindex e) (fun i => (t (e i)).numbered)
      (fun i => (D (e i)).fit.split) z ready
      (hs.pull e id (fun _ _ => rfl))
      ((h.reindex e).packet (hm.reindex e) (fun i => i.property))
    have reply := call.finish (v := fun i => QuarticJoined.reply (t (e i)).coverNumbered
      ((t (e i)).restore (L (e i)) (y i))) (fun f hv =>
        (h.reindex (e ∘ f)).restore (hm.reindex (e ∘ f)) (fun j => y (f j)) hv)
    apply reply.congr
    · intro i
      simp only [Port.log,Linked.Input.Marked.recover,Query.requests,
        dite_eq_left (show (t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
          from i.property),
        Query.requests_bind,List.append_nil]
      rfl
    intro i
    simp only [Port.output,Linked.Input.Marked.recover,Query.run,
        dite_eq_left (show (t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
          from i.property),Query.run_bind]
    rfl
  apply (Plays.done (Word.bit _ false)).congr
  · intro i
    simp only [Port.log,Linked.Input.Marked.recover,Query.requests,
      dite_eq_right (show ¬(t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
        from i.property),List.map_nil]
  intro i
  simp only [Port.output,Linked.Input.Marked.recover,Query.run,
      dite_eq_right (show ¬(t i.val).passes (Linked.Input.clipped (M i.val) (m i.val)) = true
        from i.property)]
  rfl

end GI.Quartic.OrdinaryRAM.Regular.RowFocus


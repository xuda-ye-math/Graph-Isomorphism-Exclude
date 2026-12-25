module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Alternatives

@[expose] public section

/-!
# Solving every enumerated parent image

The pairing of a representative's two columns is preserved. To select
a source cell the reader uses the inverse of its child permutation,
as required by the convention for right actions. It never reconstructs
a lift by choosing a preimage of the projected permutation.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

namespace Focus

variable {x : Session} (z : Focus x) (hd : 1 ≤ x.d) (l : z.Lifts)

abbrev trial := z.p.trial x.R z.a z.c z.u x.r x.t hd
abbrev listed := z.p.listed x.R z.a z.c z.u x.r x.t hd l
abbrev pack := First.Listed.source x.R z.p z.a z.c z.u l
abbrev inputs (i : Fin l.length) := z.p.selected z.a z.c z.u (l.get i)

theorem inputs_length (i : Fin l.length) : (z.inputs l i).length = z.q :=
  List.length_map _

theorem operand (i : Fin l.length) (j : Fin (z.inputs l i).length) :
    First.Listed.Pack.read x.s z.q (z.pack l) i.val j.val =
      x.reply ((z.inputs l i).get j) := by
  let y := j.cast (z.inputs_length l i)
  refine (First.Listed.Pack.read_eq x.R z.p z.a z.c z.u l i y).trans ?_
  have e : (z.inputs l i).get j = (z.inputs l i)[j.val] := List.get_eq_getElem
  rw [e]
  simp only [inputs,Layer.selected,List.getElem_map]
  rfl

end Focus

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem Selected.listed (data : Selected Γ x z) (hd : ∀ i, 1 ≤ (x i).d)
    (l : ∀ i, (z i).Lifts) (lifts : Scan.Batch Γ (fun i => (z i).columns (l i)))
    (live : Ready Γ x (fun i => (z i).listed (hd i) (l i))) :
    Executes Γ x (fun i => (z i).listed (hd i) (l i)) := by
  have count : Num Γ (fun i => (l i).length) := lifts.count.congr (fun _ => List.length_map _)
  have pack : Word Γ (fun i => (z i).pack (l i)) := Word.append lifts data.raw
  apply alternatives (x := x) (fun i => (z i).trial (hd i)) l live count
  intro β Δ e inc j hj trial current
  let c := fun i => (z (e i)).inputs (l (e i)) (j i)
  have len : Num Δ (fun i => (c i).length) :=
    (data.arity.weaken inc).congr (fun i => ((z (e i)).inputs_length (l (e i)) (j i)).symm)
  apply conjunction (x := fun i => x (e i)) (fun i => hd (e i)) c current len
  intro γ Θ f ext u hu
  have hs := (data.size.weaken inc).weaken ext
  have hq := (data.arity.weaken inc).weaken ext
  have hp := (pack.weaken inc).weaken ext
  exact (First.Listed.Pack.read_word hs hq hp (hj.weaken ext) hu).congr
    (fun i => (z (e (f i))).operand (l (e (f i))) (j (f i)) (u i))

end GI.Quartic.TableRAM


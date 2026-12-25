module

public import GIMachine.Quartic.Solvable.Blocks.Search
public import GIMachine.First.Atom.Pointwise.Domain

@[expose] public section

/-!
# Recovering the ordered kernel generators

The stabilizer base lists every class once per original label.  Its
repetitions matter for the exact output of the sifting procedure.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Blocks

open Formula Image GI.FiniteAlgebra GI.FiniteAlgebra.Solvable

open Atom.Pointwise

namespace Labels

variable (L : Labels)

abbrev joinedBlocks := joined L.F.view L.τ L.number

abbrev kernel := L.F.N.π.kernelList L.τ L.F.N.points L.ys L.F.N.gens

theorem base_eq :
    List.ofFn (fun i => L.F.n + L.parent i) =
      (L.ys.map Sum.inr).map (fun x => (L.joinedBlocks.e x).val) := by
  rw [List.ofFn_eq_map,← L.order,List.map_map]
  change _ = (((L.xs.map (Quotient.mk L.R)).map Sum.inr).map fun x => (L.joinedBlocks.e x).val)
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,parent,Equiv.symm_apply_apply,joinedBlocks]
  rfl

end Labels

namespace Input

variable {α : Type} {Γ : Context α} {L : α → Labels}
variable (h : Input Γ L)

include h

theorem base : Word Γ (fun a => Codec.nat.list.put
    (((L a).ys.map Sum.inr).map fun x => ((L a).joinedBlocks.e x).val)) := by
  let n := fun a => (L a).k
  have hp := (h.parent.liftFin n).read (i := Sigma.snd) (Num.finIndex Γ n)
  apply (Word.vector h.size (f := fun a i => (L a).F.n + (L a).parent i)
    ((h.data.degree.liftFin n).add hp)).congr
  intro a
  rw [← (L a).base_eq]
  rfl

theorem kernel : PermList Γ (fun a => (L a).kernel.map (L a).F.act) := by
  let v := fun a => (L a).F.view
  let s := fun a => (L a).F.N.gens
  let w := fun a => (L a).joinedBlocks
  let u := fun a => ⇑(L a).F.act
  let z := fun a => ⇑(w a).act
  let t := fun a => ⇑(L a).induced
  let m := fun a => (L a).m
  have hz := join_list (m := m) s u z t h.data.degree h.classes h.data.gens h.induced
    (fun a => left_action (v a) (L a).τ (L a).number)
    (fun a => right_action (v a) (L a).τ (L a).number)
  have hs := fastPointwise w s (fun a => (L a).ys.map Sum.inr)
    (fun a => (v a).D.points.map Sum.inl) (h.data.degree.add h.classes) hz h.base
    (original_points v (fun a => (L a).τ) (fun a => (L a).number) h.data.degree)
  exact left_list (m := m) (fun a => (L a).kernel) u z h.data.degree h.classes hs
    (fun a => left_action (v a) (L a).τ (L a).number)

end Input

end GI.RAM.First.Quartic.Inflation.Solvable.Blocks

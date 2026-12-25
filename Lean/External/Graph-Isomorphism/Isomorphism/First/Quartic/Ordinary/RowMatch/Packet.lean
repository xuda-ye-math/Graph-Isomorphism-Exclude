module

public import Isomorphism.First.Quartic.Ordinary.RowMatch.Induced
public import GIMachine.Quartic.RowMarked.Transport

@[expose] public section

/-!
# The matching table on kernel histograms

An entry is empty if the counts differ. Otherwise the ordered
transporter supplies both its representative and its generators.
The cells, the row action and the numbered list are then assembled
into the same table packet as the abstract matching problem.
-/

noncomputable section

namespace GI.RAM.Quartic.Focus.Match

open Formula First First.Image First.Quartic.Inflation GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.RAM.ShortRead

variable {α : Type} {Γ : Context α} {d m s n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)]
    {x : ∀ a, Matching.Problem (d a) (m a) (s a) (n a) (G a)}

namespace Known

variable (h : Known Γ x)
include h

theorem transport (i j : ∀ a, Fin (x a).layer.count)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (x a).numbered
      (Tables.transporter (x a).numbered (x a).induced (i a) (j a))) := by
  let R := fun a => (x a).numbered
  let P := fun a => (R a).gens.map ((R a).action.prod (x a).induced.toPerm)
  have hp := Direct.Extension.paired (fun a => (R a).gens) (fun a => (R a).action)
    (fun a => (x a).induced.toPerm) h.topDegree h.rows h.topGens h.rowGens
  have header : Word Γ (fun a => Request.header (P a)) :=
    h.topDegree.put.append (h.rows.put.append hp)
  have req : Word Γ (fun a => Align.request (P a) (i a) (j a)) :=
    header.append ((hi.add (Num.const _ 1)).put.append (hj.add (Num.const _ 1)).put)
  apply (Align.transport_word (ps := P) (i := i) (j := j) req).congr
  intro a
  exact congrArg (Payload.cosetCodec _).option.put
    (Align.projected (R a) (x a).induced (i a) (j a) (R a).action)

theorem entry (i j : ∀ a, Fin (x a).layer.count)
    (hi : Num Γ (fun a => (i a).val)) (hj : Num Γ (fun a => (j a).val)) :
    Word Γ (fun a => QuarticJoined.reply (x a).numbered ((x a).table.cell (i a) (j a))) := by
  let p := fun a => GI.Faithful.Rows.histogram (x a).layer (x a).source (i a)
  let q := fun a => GI.Faithful.Rows.histogram (x a).layer (x a).shifted (j a)
  have hl := h.histogram (fun a => (x a).source) h.source i hi
  have hr := h.histogram (fun a => (x a).shifted) h.shifted j hj
  apply (Word.iteEq hl hr (h.transport i j hi hj) (Word.bit Γ false)).congr
  intro a
  simp only [Matching.Problem.table,Tables.string,Tables.stringEntry]
  by_cases e : p a = q a
  · rw [ite_eq_left e,ite_eq_left e]
  rw [ite_eq_right e,ite_eq_right e]
  rfl

theorem packet : Word Γ (fun a => ((x a).table.packet (x a).numbered).encode) := by
  apply TablePacket.assemble (fun a => (x a).numbered.action) (fun a => (x a).numbered.gens)
    (fun a => (x a).table) h.topDegree h.rows h.topGens h.rowGens
  intro β Δ e r he i j hi hj
  exact (h.pull e r he).entry i j hi hj

end Known

end GI.RAM.Quartic.Focus.Match


module

public import Isomorphism.First.Quartic.Projection.Inflation.Listed.Request
public import GIMachine.First.Quartic.Projection.Inflation.Listed.Domain

@[expose] public section

/-!
# Reading the fixed fields of a listed step

The capacity for a single anchor and the search bound for the outer
action both come from the original capped packet. Neither is supplied
as advice on the listed-step input.
-/

namespace GI.RAM.QuarticProjection.Inflation.Marked.Request

open GI.Faithful Formula First First.Image ShortRead

theorem fields :
    Word ports (fun a => capped a.N a.t) ∧
    PermList ports (fun a => a.B.gens.map a.t.J.cover.group.subtype) ∧
    PermList ports (fun a => a.U.gens.map a.t.J.cover.group.subtype) ∧
    Word ports (fun a => Cyclic.pairs a.t a.z.data) :=
  read_payload (t := Request.t) (B := Request.B) (U := Request.U)
    (N := Request.N) (z := Request.z) (Word.input ports ())

theorem parsed :
    Num ports (fun a => projectedCap a.d a.N) ∧ Num ports Request.N ∧
    ShortRead.Packet ports (fun a => a.t.packet) := by
  obtain ⟨hc,h⟩ := parse_capped (t := Request.t) (N := Request.N) fields.1
  exact ⟨hc,parse_project (t := Request.t) (N := Request.N) h⟩

theorem degree : Num ports (fun a => a.t.points) :=
  Cyclic.points_num (t := Request.t) parsed.2.2

theorem visible :
    Num ports (fun a => @Fintype.card (points a.t a.B a.U a.hu)
      (finite a.t a.B a.U a.hu)) :=
  card_num Request.t Request.B Request.U Request.hu degree parsed.2.2.blocks
    parsed.2.2.degree fields.2.1 fields.2.2.1 (allowance parsed.1 parsed.2.1) Request.size

theorem cap (x : Request) : 2^x.t.q ≤ projectedCap x.d x.N := by
  have hn := x.t.min_measure.trans x.small
  exact (Nat.pow_le_pow_right (by decide) x.t.short).trans
    ((Scales.mk x.d).W_le_F.trans (Nat.le_mul_of_pos_right _ (by omega)))

theorem start :
    Word ports (fun x => Pullback.coset (Wreath.square (action x.t x.B x.U x.hu)) x.vertex) := by
  have c := Pullback.content (fun x : Request => Wreath.square x.t.faithful)
    (fun x => x.z.data.answer) (degree.add degree) fields.2.2.2
  exact graph_word Request.t Request.B Request.U Request.hu Request.arg Request.inside degree c

end GI.RAM.QuarticProjection.Inflation.Marked.Request

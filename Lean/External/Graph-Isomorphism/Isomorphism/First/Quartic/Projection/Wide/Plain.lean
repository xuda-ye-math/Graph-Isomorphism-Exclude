module

public import Isomorphism.First.Quartic.Projection.Wide.Service
public import Isomorphism.First.Quartic.Projection.Wide.Relations
public import Isomorphism.First.Quartic.Projection.Wide.Rows
public import GIReduce.Bound.Cyclic.Packet

@[expose] public section

/-!
# Building the ordinary projection from the saved question

The first power quotient replaces the cyclic layer. The two enlarged
cosets have the same local relation list. The size parameter is raised
to the thirteenth power as in the ordinary projection bound.
-/

namespace GI.RAM.QuarticProjection.Wide

open GI.Faithful Formula First First.Image ShortRead.Second

variable {α : Type} {Γ : Context α} {d N : α → ℕ} {t : ∀ a, TopQuestion (d a)}

theorem plain_packet (p : ShortRead.Packet Γ (fun a => (t a).packet)) :
    Word Γ (fun a => (t a).plain.packet.encode) := by
  let A := fun a => (t a).J.cover.group
  let l := fun a => (t a).J.relations 1
  let q := fun a => (t a).q
  let s := fun a => (t a).J.degree
  have rels := relations (Γ := Γ) (d := d) (j := fun _ => 1) (J := fun a => (t a).J)
    p.degree p.lifts p.rels (Num.const _ 1)
  have data := denominator (s := s) (q := q) (A := A) (l := l) p.degree p.blocks rels
  have left := enlarged (s := s) (q := q) (A := A) (l := l) (z := fun a => (t a).left)
    p.blocks rels p.left data
  have right := enlarged (s := s) (q := q) (A := A) (l := l) (z := fun a => (t a).right)
    p.blocks rels p.right data
  exact p.degree.put.append (p.blocks.put.append
    ((Word.append p.gens (Word.append rels (PermList.empty s))).append (left.append right)))

theorem plain_project (h : Word Γ (fun a => project (N a) (t a))) :
    Word Γ (fun a => project (N a ^ 13) (t a).plain) := by
  obtain ⟨hn,p⟩ := parse_project (d := d) (N := N) (t := t) h
  exact (Cap.fixed_power hn 13).put.append (plain_packet (d := d) (t := t) p)

def ordinary (x : Job) := project (x.N ^ 13) x.t.plain

theorem ordinary_word : Word input ordinary :=
  plain_project (d := Job.d) (N := Job.N) (t := Job.t)
    (parse_capped (d := Job.d) (N := Job.N) (t := Job.t) (Word.input input ())).2

end GI.RAM.QuarticProjection.Wide

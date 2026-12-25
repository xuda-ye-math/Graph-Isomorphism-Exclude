module

public import GIReduce.Graph.Rooted.Edge
public import GIMachine.Graph.Rooted.Packet.Encode

@[expose] public section

/-!
# Reading the actual replies between calls

Only the two dimensions and the wire reply enter each lookup. The
abstract generators used in the proofs are precisely those recovered
from the numbered request, with their original order and multiplicities.
-/

namespace GI.Graph.Rooted

open RAM.Formula

def firstTable (p x : ℕ) (w : Bits) : Table :=
  ⟨field w 0, Packet.readFirst p x w⟩

def secondTable (p x : ℕ) (w : Bits) : Table :=
  ⟨field w 0, Packet.readSecond p x w⟩

def askEqual (p : Picture) (x : ℕ) (w : Bits) : Bits :=
  (p.equalPacket (firstTable p.oldDomain.size x w)).encode

def askColor (p : Picture) (w : Bits) : Bits :=
  (p.colorPacket (firstTable (p.oldDomain.size+p.arcs.size) (p.arcs.size*p.arcs.size) w)).encode

def askEdge (p : Picture) (w : Bits) : Bits :=
  (p.edgePacket (firstTable p.next.oldDomain.size p.fresh.size w)
    (secondTable p.next.oldDomain.size p.fresh.size w)).encode

variable {d : ℕ} {q : Request d} (e : Numbering q) (r : Reply q)

theorem first_tracks {p x : ℕ} (hp : p = Nat.card q.P) (hx : x = Nat.card q.X) :
    (firstTable p x (e.output r)).Tracks r.elems e.first (fun g => q.faithful g.val) := by
  subst p x
  have len : (e.items r).length = r.elems.length := List.length_map _
  refine ⟨(Packet.readCount_eq _).trans len,fun i y => ?_⟩
  let j : Fin (e.items r).length := ⟨i.val,by rw [len]; exact i.isLt⟩
  apply (Packet.readFirst_eq (e.items r) j (e.first y)).trans
  have row : (e.items r).get j = e.paired (r.elems.get i).val := by
    unfold Numbering.items
    change Fin (r.elems.map (e.paired.comp (q.action.colorStabilizer q.string).subtype)).length at j
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [row]
  change (e.first (q.faithful (r.elems.get i).val (e.first.symm (e.first y)))).val = _
  rw [Equiv.symm_apply_apply]

theorem second_tracks {p x : ℕ} (hp : p = Nat.card q.P) (hx : x = Nat.card q.X) :
    (secondTable p x (e.output r)).Tracks r.elems e.second (fun g => q.action.toPerm g.val) := by
  subst p x
  have len : (e.items r).length = r.elems.length := List.length_map _
  refine ⟨(Packet.readCount_eq _).trans len,fun i y => ?_⟩
  let j : Fin (e.items r).length := ⟨i.val,by rw [len]; exact i.isLt⟩
  apply (Packet.readSecond_eq (e.items r) j (e.second y)).trans
  have row : (e.items r).get j = e.paired (r.elems.get i).val := by
    unfold Numbering.items
    change Fin (r.elems.map (e.paired.comp (q.action.colorStabilizer q.string).subtype)).length at j
    rw [List.get_eq_getElem,List.getElem_map]
    rfl
  rw [row]
  change (e.second (q.action.toPerm (r.elems.get i).val (e.second.symm (e.second y)))).val = _
  rw [Equiv.symm_apply_apply]

end GI.Graph.Rooted

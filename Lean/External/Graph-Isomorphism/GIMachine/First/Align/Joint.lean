module

public import GIMachine.First.Align.Bundle
public import GIMachine.First.Align.Transport
public import GIMachine.First.Meet.Rows

@[expose] public section

/-!
# Two projections of the same transporter search

On both projections the second column is the parent action. Thus
Schreier pruning, the chosen representative and the residual order
are the same. The results give the faithful and lower coordinates
of the same ordered group elements, without a membership oracle.
-/

namespace GI.RAM.First.Align.Bundle

open Formula GI.Graph.Rooted.Packet

variable (z : Bundle)

def pair (i : ℕ) :=
  Meet.writeRow z.n (fun j => Restrict.second z.table i j + 1) ++
    Meet.writeRow z.m (fun j => readSecond z.s z.m z.top i j + 1)

theorem lower_read (i : Fin z.generators.length) (j : Fin z.n) :
    Restrict.second z.table i.val j.val = ((z.generators.get i).2.1 j).val := by
  have h : z.lower.length = z.generators.length := List.length_map _
  apply (readSecond_eq z.lower ⟨i.val,h.symm ▸ i.isLt⟩ j).trans
  simp [lower]

theorem upper_read (i : Fin z.generators.length) (j : Fin z.m) :
    readSecond z.s z.m z.top i.val j.val = ((z.generators.get i).2.2 j).val := by
  have h : z.upper.length = z.generators.length := List.length_map _
  apply (readSecond_eq z.upper ⟨i.val,h.symm ▸ i.isLt⟩ j).trans
  simp [upper]

theorem pair_eq (i : Fin z.generators.length) :
    z.pair i.val = Request.pairBits (z.generators.get i).2 := by
  apply congrArg₂ List.append
  · exact Meet.writeRow_eq _ _ fun j => congrArg (· + 1) (z.lower_read i j)
  · exact Meet.writeRow_eq _ _ fun j => congrArg (· + 1) (z.upper_read i j)

theorem joint_eq : Request.header z.joint =
    Codec.nat.put z.n ++ (Codec.nat.put z.m ++
      (Codec.nat.put z.generators.length ++ (List.range z.generators.length).flatMap z.pair)) := by
  rw [Request.header,Request.pairs,joint,List.length_map,List.flatMap_map,
    Meet.produce_list _ z.generators (Request.pairBits ∘ Prod.snd) z.pair_eq]
  rfl

variable {α : Type} {Γ : Context α} {v : α → Bundle}

theorem joint_word (h : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => Request.header (v x).joint) := by
  have pkt := table_word h
  have n : Num Γ (fun x => (v x).n) := Restrict.rows_num pkt
  have m := m_num h
  have count : Num Γ (fun x => (v x).generators.length) :=
    (Restrict.gens_num pkt).congr (fun _ => List.length_map _)
  have i := (Num.index Γ).lift
  have j := Num.index Γ.bind
  have left := Restrict.second_num pkt.lift.lift i j
  have right := readSecond_num (s_num h).lift.lift m.lift.lift (top_word h).lift.lift i j
  have R := n.lift.put.append (Word.tabulate' n.lift (left.add (Num.const _ 1)).put)
  have S := m.lift.put.append (Word.tabulate' m.lift (right.add (Num.const _ 1)).put)
  exact (n.put.append (m.put.append (count.put.append (Word.tabulate' count (R.append S))))).congr
    (fun x => (v x).joint_eq.symm)

theorem indices_word (h : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => indices (v x).a (v x).b) :=
  ((a_num h).add (Num.const _ 1)).put.append ((b_num h).add (Num.const _ 1)).put

theorem faithful_word (h : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => reply (v x).upper (v x).a (v x).b) := by
  have header := (s_num h).put.append ((m_num h).put.append (top_word h))
  exact transport_word (ps := fun x => (v x).upper) (i := fun x => (v x).a)
    (j := fun x => (v x).b) (header.append (indices_word h))

theorem row_word (h : Word Γ (fun x => (v x).wire)) :
    Word Γ (fun x => reply (v x).joint (v x).a (v x).b) :=
  transport_word ((joint_word h).append (indices_word h))

end GI.RAM.First.Align.Bundle

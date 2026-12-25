module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Read
public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Bounds

@[expose] public section

/-!
# Bounding a whole attachment by its parent scale

The homogeneous blocks have positive dimension and their dimensions
sum to that of the original simple module. This bounds the number of
labels without reading a constituent dimension from the packet. Even
a full square table of clipped replies has polynomial total length.
-/

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM.Formula GI.Faithful
open Jobs.Transport.Fits (counted fields rows)

namespace Query

def cellBound (s : ℕ) := 1 + (Payload.listBound s + Payload.permBound s)

def packet (s : ℕ) :=
  Jobs.Transport.Fits.packet s + (s+1) + counted s (rows s) + rows s +
    counted s (counted s (cellBound s)) + Payload.listBound s

private theorem counted_poly {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun s => counted s (f s)) :=
  (Poly.input.add (Poly.const 1)).add (Poly.input.mul h)

theorem packet_poly : Poly packet := by
  have a := Poly.input.add (Poly.const 1)
  have b : Poly fields := counted_poly a
  have c : Poly rows := counted_poly b
  have sq : Poly (fun s => s^2) := by simpa only [pow_two] using Poly.input.mul Poly.input
  have l : Poly Payload.listBound := (sq.add (Poly.const 1)).add (sq.mul b)
  have r : Poly cellBound := (Poly.const 1).add (l.add b)
  exact ((((Jobs.Transport.Fits.packet_poly.add a).add (counted_poly c)).add c).add
    (counted_poly (counted_poly r))).add l

variable {q : Query} {s : ℕ} (h : Jobs.Transport.Fits q.parent s)

private theorem count {X : Type} (c : Codec X) (l : List X) (k : ℕ) (hl : l.length ≤ s)
    (hz : ∀ x ∈ l, (c.put x).length ≤ k) :
    (c.list.put l).length ≤ counted s k :=
  (c.list_length_le l k hz).trans
    (Nat.add_le_add (Nat.succ_le_succ hl) (Nat.mul_le_mul_right k hl))

private theorem monotone {n : ℕ} (hn : n ≤ s) :
    Payload.permBound n ≤ Payload.permBound s ∧ Payload.listBound n ≤ Payload.listBound s := by
  have p : Payload.permBound n ≤ Payload.permBound s :=
    Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul hn (Nat.succ_le_succ hn))
  have u := Nat.pow_le_pow_left hn 2
  exact ⟨p,Nat.add_le_add (Nat.succ_le_succ u) (Nat.mul_le_mul u p)⟩

include h

theorem blocks : Fintype.card q.a.labels ≤ s := by
  have pos := q.child.problem.degree_positive q.a.system q.a.base
  exact (Nat.le_mul_of_pos_right _ pos).trans
    ((q.child.problem.degree_partition q.a.system q.a.base).le.trans h.dimension)

theorem order_length : (labels q.a).length ≤ s :=
  (labels_length q.a).trans (blocks h)

theorem index (i : q.a.labels) : label q.a i ≤ s :=
  (List.idxOf_lt_length_of_mem (labels_full q.a i)).le.trans (order_length h)

theorem cuts_size : (Codec.nat.list.list.list.put q.cuts).length ≤ counted s (rows s) := by
  refine count _ _ _ ((List.length_map _).le.trans (order_length h)) ?_
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact h.matrix_size (q.a.system.cut i)

theorem actions_size : (Codec.nat.list.list.put q.actions).length ≤ rows s := by
  refine count _ _ _ ((List.length_map _).le.trans h.gens) ?_
  intro x hx
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
  refine count _ _ _ ((List.length_map _).le.trans (order_length h)) ?_
  intro k hk
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hk
  rw [Codec.nat_length]
  exact Nat.succ_le_succ (index h _)

theorem cells_size :
    ((Payload.cosetCodec q.n).option.list.list.put q.cells).length ≤
      counted s (counted s (cellBound s)) := by
  refine count _ _ _ ((List.length_map _).le.trans (order_length h)) ?_
  intro l hl
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hl
  refine count _ _ _ ((List.length_map _).le.trans (order_length h)) ?_
  intro z hz
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hz
  obtain ⟨hp,hl⟩ := monotone h.degree
  exact (vectorReply_length q.child.frame (q.a.cells i k)).trans
    (Nat.add_le_add_left (Nat.add_le_add hl hp) _)

theorem roots_size :
    ((Codec.permutation q.n).list.put q.roots).length ≤ Payload.listBound s := by
  apply (Payload.list_length q.roots _).trans (monotone h.degree).2
  simpa only [roots,List.length_map,n,parent,Jobs.Transport.Query.n,child,pow_two,
    Nat.card_eq_fintype_card] using q.a.short

theorem size : q.word.length ≤ packet s := by
  simp only [word,attachmentWord,List.length_append,Codec.nat_length]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add (Nat.add_le_add h.length (Nat.succ_le_succ (index h _))) (cuts_size h))
        (actions_size h))
      (cells_size h))
    (roots_size h)

end Query
end GI.Quartic.Large.Linear.Jobs.Join

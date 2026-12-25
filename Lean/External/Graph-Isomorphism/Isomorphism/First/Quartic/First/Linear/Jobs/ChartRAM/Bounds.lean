module

public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Columns

@[expose] public section

/-!
# A uniform bound on the bit length of a chart

Only the number of rows, the two permutation degrees and explicit list
lengths enter this bound. The same estimate covers both chart sources,
including requests with empty generator lists.
-/

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM.Formula GI.Faithful

structure Fits (q : Query) (s : ℕ) : Prop where
  large : 3 ≤ s
  measure : q.measure ≤ s
  degree : q.n ≤ s
  top : q.s ≤ s
  copies : q.copies ≤ s
  indices : q.C.rows.length ≤ s
  rows : q.B.length ≤ s
  roots : q.C.roots.length ≤ s
  invisible : q.C.invisible.length ≤ s
  first : q.r.first.length ≤ s
  second : q.r.second.generators.length ≤ s

namespace Fits

def counted (s k : ℕ) := s + 1 + s * k
def fields (s : ℕ) := counted s (s+1)
def perms (s : ℕ) := counted s (fields s)
def item (s : ℕ) := fields s + (fields s + fields s)
def packet (s : ℕ) :=
  s+1 + fields s + fields s + fields s + counted s (item s) + perms s + perms s +
    (perms s + (perms s + fields s))

private theorem counted_poly {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun s => counted s (f s)) :=
  (Poly.input.add (Poly.const 1)).add (Poly.input.mul h)

theorem packet_poly : Poly packet := by
  have a := Poly.input.add (Poly.const 1)
  have b : Poly fields := counted_poly a
  have c : Poly perms := counted_poly b
  have e : Poly item := b.add (b.add b)
  exact ((((((a.add b).add b).add b).add (counted_poly e)).add c).add c).add (c.add (c.add b))

variable {q : Query} {s : ℕ}

private theorem count {T : Type} (c : Codec T) (l : List T) (k : ℕ)
    (hl : l.length ≤ s) (h : ∀ x ∈ l, (c.put x).length ≤ k) :
    (c.list.put l).length ≤ counted s k :=
  (c.list_length_le l k h).trans
    (Nat.add_le_add (Nat.succ_le_succ hl) (Nat.mul_le_mul_right k hl))

private theorem perm {n : ℕ} (hn : n ≤ s) (g : Perm n) :
    ((Codec.permutation n).put g).length ≤ fields s :=
  (Codec.permutation_length_le g).trans
    (Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul hn (Nat.succ_le_succ hn)))

theorem header_size (h : Fits q s) : (Codec.nat.list.put q.header).length ≤ fields s := by
  refine count Codec.nat q.header (s+1) (s := s) h.large ?_
  intro n hn
  rw [Codec.nat_length]
  apply Nat.succ_le_succ
  simp only [Query.header,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl
  · exact h.degree
  · exact h.top
  · exact h.copies

theorem slot_le (h : Fits q s) (i : Option q.I) : slot q.C i ≤ s := by
  cases i with
  | none => exact Nat.zero_le _
  | some i => exact (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem (q.C.complete i))).trans h.indices

theorem slots (h : Fits q s) (f : q.I → Option q.I) :
    (Codec.nat.list.put (q.C.rows.map fun i => slot q.C (f i))).length ≤ fields s := by
  refine count _ _ _ ((List.length_map _).le.trans h.indices) ?_
  intro m hm
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
  rw [Codec.nat_length]
  exact Nat.succ_le_succ (h.slot_le _)

theorem owner_size (h : Fits q s) : (Codec.nat.list.put q.owners).length ≤ fields s := by
  refine count Codec.nat q.owners (s+1) (s := s) (by simpa [Query.owners] using h.degree) ?_
  intro m hm
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
  rw [Codec.nat_length]
  exact Nat.succ_le_succ (h.slot_le _)

theorem row_size (h : Fits q s) (g : q.H) :
    ((rowCodec q.n q.s).put (chartRow q.C q.L q.top g)).length ≤ item s := by
  simp only [rowCodec,chartRow,Codec.pair,List.length_append]
  exact Nat.add_le_add (perm h.degree _)
    (Nat.add_le_add (perm h.top _) (h.slots (fun i => q.L.slots g (some i))))

theorem rows_size (h : Fits q s) :
    ((rowCodec q.n q.s).list.put q.rows).length ≤ counted s (item s) := by
  refine count _ _ _ ((List.length_map _).le.trans h.rows) ?_
  intro u hu
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hu
  exact h.row_size g

theorem elements (h : Fits q s) {l : List q.H} (hl : l.length ≤ s) :
    ((Codec.permutation q.n).list.put (l.map q.cover)).length ≤ perms s :=
  count _ _ _ ((List.length_map _).le.trans hl) (fun g _ => perm h.degree g)

theorem length (h : Fits q s) : q.word.length ≤ packet s := by
  simp only [Query.word,chartWord,chartBase,requestCodec,Payload.cosetCodec,Codec.via,
    Codec.pair,GeneratorCoset.project,List.length_append,Codec.nat_length]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add
            (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ h.measure) h.header_size)
              (h.slots some))
            h.owner_size)
          h.rows_size)
        (h.elements h.roots))
      (h.elements h.invisible))
    (Nat.add_le_add (h.elements h.first)
      (Nat.add_le_add (h.elements h.second) (perm h.degree _)))

end Fits
end GI.Quartic.Large.Linear.Jobs.ChartRAM

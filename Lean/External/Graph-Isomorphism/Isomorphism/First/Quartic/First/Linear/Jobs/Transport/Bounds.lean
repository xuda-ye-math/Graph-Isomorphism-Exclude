module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Transport.Gate

@[expose] public section

/-!
# A polynomial bound for variable-length vector packets

Bound every field by one common scale. In particular no permutation is
treated as a unit-cost object. A nested counted list of at most `s` rows,
each of length at most `k`, occupies at most `s + 1 + s * k` bits.
-/

namespace GI.Quartic.Large.Linear.Jobs.Transport

open GI.RAM.Formula GI.Vector.Affine.Frame.VectorPair

/-- The data needed to bound the word. These inequalities do not require
a bound on the order of the permutation group. -/
structure Fits (q : Query) (s : ℕ) : Prop where
  large : 5 ≤ s
  measure : q.measure ≤ s
  prime : q.p ≤ s
  degree : q.n ≤ s
  dimension : q.u ≤ s
  support : q.w ≤ s
  top : q.v ≤ s
  points : q.N.points.length ≤ s
  span : q.N.coords.gens.length ≤ s
  tests : q.N.coords.tests.length ≤ s
  gens : q.N.gens.length ≤ s
  roots : q.A.roots.length ≤ s

namespace Fits

def counted (s k : ℕ) := s + 1 + s * k
def fields (s : ℕ) := counted s (s + 1)
def rows (s : ℕ) := counted s (fields s)
def item (s : ℕ) := fields s + (fields s + (fields s + rows s))
def packet (s : ℕ) :=
  s + 1 + fields s + fields s + rows s + counted s (item s) + rows s + (fields s + fields s)

private theorem counted_poly {f : ℕ → ℕ} (h : Poly f) :
    Poly (fun s => counted s (f s)) :=
  (Poly.input.add (Poly.const 1)).add (Poly.input.mul h)

theorem packet_poly : Poly packet := by
  have a := Poly.input.add (Poly.const 1)
  have b : Poly fields := counted_poly a
  have c : Poly rows := counted_poly b
  have e : Poly item := b.add (b.add (b.add c))
  exact (((((a.add b).add b).add c).add (counted_poly e)).add c).add (b.add b)

variable {q : Query} {s : ℕ}

private theorem count {X : Type} (c : Codec X) (l : List X) (k : ℕ) (hl : l.length ≤ s)
    (h : ∀ x ∈ l, (c.put x).length ≤ k) :
    (c.list.put l).length ≤ counted s k :=
  (c.list_length_le l k h).trans
    (Nat.add_le_add (Nat.succ_le_succ hl) (Nat.mul_le_mul_right k hl))

private theorem perm {n : ℕ} (hn : n ≤ s) (g : Equiv.Perm (Fin n)) :
    ((Codec.permutation n).put g).length ≤ fields s :=
  (Codec.permutation_length_le g).trans
    (Nat.add_le_add (Nat.succ_le_succ hn) (Nat.mul_le_mul hn (Nat.succ_le_succ hn)))

theorem header_size (h : Fits q s) : (Codec.nat.list.put q.header).length ≤ fields s := by
  apply count _ _ _ ((by decide : 4 ≤ 5).trans h.large)
  intro n hn
  rw [Codec.nat_length]
  apply Nat.succ_le_succ
  simp only [Query.header,List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl
  · exact h.prime
  · exact h.degree
  · exact h.support
  · exact h.top

theorem point_size (h : Fits q s) : (Codec.nat.list.put q.points).length ≤ fields s := by
  refine count _ _ _ ((List.length_map _).le.trans h.points) ?_
  intro n hn
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hn
  rw [Codec.nat_length]
  exact Nat.succ_le_succ ((q.N.number x).isLt.le.trans h.degree)

theorem record_size (h : Fits q s) (v : q.N.V) :
    (Codec.nat.list.put (record q.N v)).length ≤ fields s := by
  refine count _ _ _ ((List.length_map _).le.trans h.tests) ?_
  intro n hn
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hn
  rw [Codec.nat_length]
  exact Nat.succ_le_succ ((ZMod.val_lt (c v)).le.trans h.prime)

theorem matrix_size (h : Fits q s) (f : q.N.V → q.N.V) :
    (Codec.nat.list.list.put (linearRows q.N f)).length ≤ rows s := by
  refine count _ _ _ ((List.length_map _).le.trans h.span) ?_
  intro l hl
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hl
  exact h.record_size _

theorem generator_size (h : Fits q s) (g : q.N.G) :
    ((rowCodec q.n q.w q.v).put (generator q.N q.A g)).length ≤ item s := by
  simp only [rowCodec,generator,Codec.pair,List.length_append]
  exact Nat.add_le_add (perm h.degree _)
    (Nat.add_le_add (perm h.top _) (Nat.add_le_add (perm h.support _) (h.matrix_size _)))

theorem generators_size (h : Fits q s) :
    ((rowCodec q.n q.w q.v).list.put q.rows).length ≤ counted s (item s) := by
  refine count _ _ _ ((List.length_map _).le.trans h.gens) ?_
  intro l hl
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hl
  exact h.generator_size g

theorem roots_size (h : Fits q s) :
    ((Codec.permutation q.n).list.put q.roots).length ≤ rows s :=
  count _ _ _ ((List.length_map _).le.trans h.roots) (fun g _ => perm h.degree g)

theorem length (h : Fits q s) : q.word.length ≤ packet s := by
  simp only [Query.word,vectorWord,vectorBase,Codec.pair,List.length_append,Codec.nat_length]
  exact Nat.add_le_add
    (Nat.add_le_add
      (Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.succ_le_succ h.measure) h.header_size)
            h.point_size)
          (h.matrix_size id))
        h.generators_size)
      h.roots_size)
    (Nat.add_le_add (h.record_size q.x) (h.record_size q.y))

theorem polynomial (g : Gate) :
    ∃ A b : ℕ, ∀ (s : ℕ) (q : Query), Fits q s → g.A * (q.word.length + 1)^g.b + 5 ≤ A * (s+1)^b := by
  have stage : Poly (fun n => g.A * (n + 1)^g.b) := ⟨g.A,g.b,fun _ => le_rfl⟩
  obtain ⟨C,k,h⟩ := (stage.comp packet_poly).add (Poly.const 5)
  exact ⟨C,k,fun s q fit => (Nat.add_le_add_right (Nat.mul_le_mul_left g.A
    (Nat.pow_le_pow_left (Nat.succ_le_succ fit.length) g.b)) 5).trans (h s)⟩

end Fits
end GI.Quartic.Large.Linear.Jobs.Transport

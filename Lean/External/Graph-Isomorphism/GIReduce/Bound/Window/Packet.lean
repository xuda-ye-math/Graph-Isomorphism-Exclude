module

public import GIReduce.Bound.Window.Restore

@[expose] public section

/-!
# Bit packets for binary stabilizer questions

The degree, generator list and shift are followed by the n binary
marks. The inverse convention used for the answer changes neither
the number of permutations nor the size of a permutation row.
-/

namespace GI.Faithful.Window.Task

open GI.Tables

variable (q : Task)

def encode : Bits :=
  Codec.nat.put q.n ++ (Payload.cosetCodec q.n).put ⟨q.gens,q.shift⟩ ++ List.ofFn q.mark

def read (w : Bits) : Option Task := do
  let (n,t) ← Codec.nat.read w
  let (c,r) ← (Payload.cosetCodec n).read t
  let m ← Codec.asVector n r
  return ⟨n,c.generators,c.rep,m⟩

theorem read_encode : read q.encode = some q := by
  have he := (Codec.asVector_iff q.n (List.ofFn q.mark) q.mark).mpr rfl
  simp [read,encode,List.append_assoc,he]

def respond (r : q.Reply) := (Payload.cosetCodec q.n).option.put r

theorem roundtrip (r : q.Reply) : (Payload.cosetCodec q.n).option.decode (q.respond r) = some r := by
  simp [respond]

def size := 16 + q.n

theorem small : 16 ≤ q.size := Nat.le_add_right _ _

theorem degree : q.n + 1 ≤ q.size := by unfold size; omega

theorem perm_bound : Payload.permBound q.n ≤ q.size^3 := by
  have hs := q.small
  exact Size.plus (by omega : 2 ≤ q.size) (Size.one q.degree)
    (Size.mul (Size.one ((Nat.le_succ _).trans q.degree)) (Size.one q.degree))

theorem count : 2*q.n*(2*q.n) ≤ q.size^4 := by
  have hn := q.small
  have h := Size.mul (Size.one (by omega : 2 ≤ q.size)) (Size.one ((Nat.le_succ _).trans q.degree))
  exact Size.mul h h

theorem coset_bound (z : GeneratorCoset (Perm q.n)) (hz : z.generators.length ≤ q.size^4) :
    ((Payload.cosetCodec q.n).put z).length ≤ q.size^9 := by
  have hn := q.small
  have h₂ : 2 ≤ q.size := by omega
  change (((Codec.permutation q.n).list.put z.generators) ++
    ((Codec.permutation q.n).put z.rep)).length ≤ _
  rw [List.length_append]
  have h := (Codec.permutation q.n).list_length_le z.generators (Payload.permBound q.n)
    (fun _ _ => Codec.permutation_length_le _)
  exact Size.plus h₂ (h.trans (Size.plus h₂ (Size.plus h₂ hz (Size.one (by omega : 1 ≤ q.size)))
    (Size.mul hz q.perm_bound))) ((Codec.permutation_length_le _).trans q.perm_bound)

theorem response_size {r : q.Reply} (h : q.Valid r) : (q.respond r).length ≤ q.size^10 := by
  have hn := q.small
  cases r with
  | none => exact (show 1 ≤ q.size by omega).trans (Nat.le_self_pow (by decide) _)
  | some z =>
    change (true :: (Payload.cosetCodec q.n).put z).length ≤ _
    rw [List.length_cons]
    exact Size.plus (by omega : 2 ≤ q.size)
      (q.coset_bound z ((h.2 z rfl).trans q.count)) (Size.one (by omega : 1 ≤ q.size))

theorem request_size (h : q.gens.length ≤ 2*q.n) : q.encode.length ≤ q.size^11 := by
  rw [encode,List.length_append,List.length_append,Codec.nat_length,List.length_ofFn]
  have hn := q.small
  have h₂ : 2 ≤ q.size := by omega
  have hs : q.n ≤ q.size := (Nat.le_succ _).trans q.degree
  have hh : q.gens.length ≤ q.size^4 :=
    Size.up h₂ (h.trans (Size.mul (Size.one h₂) (Size.one hs))) (by decide)
  have hu := q.coset_bound ⟨q.gens,q.shift⟩ hh
  have hv := Size.plus h₂ (Size.one q.degree) hu
  exact Size.plus h₂ hv (Size.one hs)

end GI.Faithful.Window.Task

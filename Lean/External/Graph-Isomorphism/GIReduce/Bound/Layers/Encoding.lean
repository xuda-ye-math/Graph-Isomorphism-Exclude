module

public import GIReduce.Bound.Layers.Rows

@[expose] public section

/-!
# Bit bounds for paired cosets and normal generators

Every paired lift keeps its two rows adjacent, including the two
representatives. The generator count after the terminal lift is
polynomial in the original packet. All later lists enjoy the same
bound on the very same degree.
-/

namespace GI.Faithful

open GI.Tables

variable {d : ℕ} (t : TopQuestion d)

namespace TopQuestion

abbrev Twin := Row t.J.degree t.q × Row t.J.degree t.q

def twin (z : t.Source × t.Source) : t.Twin := (Packet.row z.1,Packet.row z.2)

theorem twin_injective : Function.Injective t.twin :=
  Packet.row_injective.prodMap Packet.row_injective

def twinCodec : Codec t.Twin :=
  (Packet.rowCodec t.J.degree t.q).pair (Packet.rowCodec t.J.degree t.q)

def pairCodec := t.twinCodec.list.pair t.twinCodec

variable (p : GeneratorCoset (t.Source × t.Source))

def pairData := (p.generators.map t.twin,t.twin p.rep)

def pairBits := t.pairCodec.put (t.pairData p)

theorem read_pair (tail : Bits) : t.pairCodec.read (t.pairBits p ++ tail) =
    some (t.pairData p,tail) := by simp [pairBits]

theorem pair_injective : Function.Injective t.pairBits := by
  intro a b he
  have hh := t.read_pair a []
  rw [he,t.read_pair] at hh
  have hg := congrArg Prod.fst (Option.some.inj hh)
  have h₁ := (List.map_injective_iff.mpr t.twin_injective) (congrArg Prod.fst hg)
  have h₂ := t.twin_injective (congrArg Prod.snd hg)
  cases a
  cases b
  cases h₁
  cases h₂
  rfl

theorem twin_length (z : t.Twin) : (t.twinCodec.put z).length ≤ t.measure^6 := by
  have hd := t.degree_le
  have hn := t.min_measure
  have h₂ : 2 ≤ t.measure := by omega
  have hm := Size.row h₂ (by omega : t.J.degree + 1 ≤ t.measure)
    (by omega : t.q + 1 ≤ t.measure)
  rw [twinCodec,Codec.pair,List.length_append]
  exact Size.add h₂ (hm _) (hm _)

theorem pair_length (h : p.generators.length ≤ t.measure^108) :
    (t.pairBits p).length ≤ t.measure^116 := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  rw [pairBits,pairCodec,Codec.pair,List.length_append]
  exact Size.plus h₂ (Size.list (k := 108) (m := 6) _ _ h₂
    (by rw [pairData,List.length_map]; exact h) (by decide) (fun _ _ => t.twin_length _))
    (t.twin_length _)

end TopQuestion

namespace Layer.Slice

variable {J : TopBase d} (B : Slice J)

def generatorBits := (Codec.permutation J.degree).list.put
  (B.gens.map J.cover.group.subtype)

theorem generators_size {N : ℕ} (hN : 2 ≤ N) (hs : J.degree + 1 ≤ N) :
    B.generatorBits.length ≤ N^5 :=
  Size.list (k := 2) (m := 2) _ _ hN
    (by rw [List.length_map]; exact B.length.trans (Nat.pow_le_pow_left (by omega) _))
    (by decide) (fun _ _ => Size.permutation hs _)

def commutatorBits := (Codec.permutation J.degree).list.put
  ((NormalList.commutators B.gens B.gens).map J.cover.group.subtype)

theorem commutators_size {N : ℕ} (hN : 2 ≤ N) (hs : J.degree + 1 ≤ N) :
    B.commutatorBits.length ≤ N^7 := by
  have hl := B.length.trans (Nat.pow_le_pow_left (by omega : J.degree ≤ N) _)
  exact Size.list (k := 4) (m := 2) _ _ hN
    (by rw [List.length_map,NormalList.commutators_length]; exact Size.mul hl hl)
    (by decide) (fun _ _ => Size.permutation hs _)

end Layer.Slice
end GI.Faithful

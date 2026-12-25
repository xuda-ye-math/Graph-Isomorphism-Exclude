module

public import GIReduce.Bound.Solvable.Queries
public import GIReduce.Bound.Solvable.Plan
public import GIReduce.Bound.Layers.Encoding
public import Mathlib.Data.Nat.Size

@[expose] public section

/-!
# Explicit sizes of action tests and coordinate requests

A vector passed to a membership test is represented by any original
permutation projecting to that vector. The answer is independent of
this choice. The width used to find its characteristic is stored in
binary. Unary storage suffices for the small characteristic itself.
-/

namespace GI.Faithful.Layer.Slice

open GI.Tables
open scoped IsMulCommutative

variable {d N : ℕ} {J : TopBase d} (B U : Slice J)

def bracketBits := (Codec.permutation J.degree).list.put
  ((NormalList.commutators (tail J).gens U.gens).map J.cover.group.subtype)

theorem bracket_bits (hn : 2 ≤ N) (hs : J.degree + 1 ≤ N) :
    U.bracketBits.length ≤ N^7 := by
  have hl := Nat.pow_le_pow_left (by omega : J.degree ≤ N) 2
  exact Size.list (k := 4) (m := 2) _ _ hn
    (by rw [List.length_map,NormalList.commutators_length]
        exact Size.mul ((tail J).length.trans hl) (U.length.trans hl))
    (by decide) (fun _ _ => Size.permutation hs _)

theorem width_bits (h : B.group ≤ U.group) :
    (B.width U).bits.length ≤ J.degree^2 + 1 := by
  have ht := card_le_degree_pow J.domain.ρ J.domain.faithful
  rw [Nat.card_fin,← sq] at ht
  rw [Nat.size_eq_bits_len,Nat.size_le,B.width_eq U h]
  have hi := (B.factor U).card_le_card_group.trans
    ((Nat.card_le_card_of_surjective B.cover.project B.cover.project_surjective).trans ht)
  exact lt_of_le_of_lt hi (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

abbrev Test := List U.group × Additive (B.factor U)

def members (r : B.Test U) := r.1.map U.group.subtype ++ B.gens

def raw (r : B.Test U) (g : J.cover.group) :=
  ((B.members U r).map J.cover.group.subtype,g.val)

def codec (s : ℕ) := (Codec.permutation s).list.pair (Codec.permutation s)

def packet (r : B.Test U) (g : J.cover.group) := (codec J.degree).put (B.raw U r g)

theorem read_packet (r : B.Test U) (g : J.cover.group) (rest : Bits) :
    (codec J.degree).read (B.packet U r g ++ rest) = some (B.raw U r g,rest) :=
  Codec.read_put _ _ _

theorem packet_bits (r : B.Test U) (g : J.cover.group) (hl : r.1.length ≤ J.degree^2)
    (hn : 2 ≤ N) (hs : J.degree + 1 ≤ N) : (B.packet U r g).length ≤ N^7 := by
  have hc := Nat.pow_le_pow_left (by omega : J.degree ≤ N) 2
  have hr : (B.members U r).length ≤ N^3 := by
    rw [members,List.length_append,List.length_map]
    exact Size.add hn (hl.trans hc) (B.length.trans hc)
  rw [packet,codec,Codec.pair,List.length_append]
  exact Size.plus hn (Size.list (k := 3) (m := 2) _ _ hn
    (by rw [raw,List.length_map]; exact hr) (by decide)
    (fun _ _ => Size.permutation hs _)) (Size.permutation hs _)

variable [v : B.VectorLayer U]

abbrev probeSystem := B.suffix U (B.characteristic U)

theorem realized (r : B.Test U) (g : J.cover.group) (hg : B.cover.project g = r.2.toMul.val) :
    (B.probeSystem U).service r = J.domain.member (B.members U r) g := by
  change B.projected (r.1.map U.group.subtype) r.2.toMul.val = _
  rw [← hg]
  rfl

theorem represented (r : B.Test U) : ∃ g : J.cover.group,
    B.cover.project g = r.2.toMul.val ∧
    (B.probeSystem U).service r = J.domain.member (B.members U r) g := by
  obtain ⟨g,hg⟩ := B.cover.project_surjective r.2.toMul.val
  exact ⟨g,hg,B.realized U r g hg⟩

theorem prime_bits : (Codec.nat.put (B.characteristic U)).length ≤ J.degree+1 := by
  rw [Codec.nat_length]
  exact Nat.succ_le_succ v.small

theorem probe_cost (i : ℕ) (z : Additive (B.factor U)) (hn : 2 ≤ N)
    (hs : J.degree + 2 ≤ N) :
    let s := B.probeSystem U
    let p := s.dialogue U.handles i z
    p.localCost s.service ≤ N^3 ∧ (p.requests s.service).length ≤ N^3 ∧
    ∀ r ∈ p.requests s.service, ∀ g, (B.packet U r g).length ≤ N^7 := by
  let s := B.probeSystem U
  have hu : U.handles.length ≤ J.degree^2 :=
    (Service.liftList_length _ _ _).le.trans U.length
  have he : s.scalars.length = B.characteristic U := B.scalars_length U _
  have hm : U.handles.length * (s.scalars.length+2) ≤ N^3 := by
    have := v.small
    exact Size.mul (hu.trans (Nat.pow_le_pow_left (by omega) 2)) (Size.one (by omega))
  obtain ⟨ha,hb,hc⟩ := s.dialogue_limit U.handles i z
  exact ⟨ha.trans hm,hb.trans hm,fun r hr g =>
    B.packet_bits U r g ((hc r hr).trans hu) hn (by omega)⟩

theorem probe_correct (c : Additive (B.factor U) →ₗ[ZMod (B.characteristic U)]
    ZMod (B.characteristic U)) (hc : c ∈ (B.chart U).tests) :
    ∃ i < U.handles.length, ∀ z,
      ((B.probeSystem U).dialogue U.handles i z).run (B.probeSystem U).service = c z := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
  exact ⟨i,List.mem_range.mp hi,fun z => (B.probeSystem U).dialogue_run U.handles i z⟩

end GI.Faithful.Layer.Slice

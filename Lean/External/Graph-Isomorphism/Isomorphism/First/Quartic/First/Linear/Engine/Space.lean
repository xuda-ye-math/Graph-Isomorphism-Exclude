module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic
public import GIMachine.First.Cap.Log

@[expose] public section

/-!
# Work space during both traversals

The current slice uses at most the square of the degree many
generators. Each paired answer has the established generator bound,
and each generator is a pair of base permutations. These bounds also
cover the final partially processed layer.
-/

namespace GI.Quartic.Large.Linear.Engine

variable {phase : Phase}

open GI.RAM GI.RAM.Formula GI.RAM.First.Cap GI.Faithful

namespace Sample

variable (x : Sample)

/-- Pair storage uses the input measure alone, independently of either list cutoff. -/
def pairLimit :=
  let b := (x.j.measure^13)^108
  let p := Payload.permBound x.j.degree
  b+1+b*(p+p)+(p+p)+1

theorem layer_limit (B : x.Slice) :
    (x.layer B).length ≤ Payload.listBound x.j.degree :=
  Payload.list_length (x.list B) (by
    change (B.gens.map x.t.J.cover.group.subtype).length ≤ _
    rw [List.length_map]
    exact B.length)

theorem pair_limit (z : x.t.Pairs) (hz : x.short z) :
    (x.pairs z).length ≤ x.pairLimit := by
  let p := Payload.permBound x.j.degree
  let c := (Codec.permutation x.j.degree).pair (Codec.permutation x.j.degree)
  have hl (g : x.t.Source × x.t.Source) : (c.put (x.twin g)).length ≤ p+p := by
    rw [show c.put (x.twin g) = (Codec.permutation x.j.degree).put (x.base g.1) ++
      (Codec.permutation x.j.degree).put (x.base g.2) from rfl,List.length_append]
    exact Nat.add_le_add (Codec.permutation_length_le _) (Codec.permutation_length_le _)
  rw [pairs]
  cases he : z.answer with
  | none => exact Nat.succ_le_succ (Nat.zero_le _)
  | some a =>
    have h := (hz a he).trans (Nat.pow_le_pow_left (x.j.single_size x.hd) 108)
    have hm := c.list_length_le (a.generators.map x.twin) (p+p) (by
      intro _ hg
      obtain ⟨g,_,rfl⟩ := List.mem_map.mp hg
      exact hl g)
    rw [List.length_map] at hm
    change (true :: (c.list.put (a.generators.map x.twin) ++ c.put (x.twin a.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Nat.add_le_add_right (Nat.add_le_add (hm.trans
      (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))) (hl _)) _

end Sample

variable {α : Type} {Γ : Context α} {x : α → Sample} (h : Given Γ x phase)

include h

theorem Given.permBound : Num Γ (fun i => Payload.permBound (x i).j.degree) :=
  (h.n.add (Num.const _ 1)).add (h.n.mul (h.n.add (Num.const _ 1)))

theorem Given.listBound : Num Γ (fun i => Payload.listBound (x i).j.degree) :=
  ((fixed_power h.n 2).add (Num.const _ 1)).add ((fixed_power h.n 2).mul h.permBound)

theorem Given.pairLimit : Num Γ (fun i => (x i).pairLimit) := by
  have p := h.permBound.add h.permBound
  have b := fixed_power (fixed_power h.measure 13) 108
  exact (((b.add (Num.const _ 1)).add (b.mul p)).add p).add (Num.const _ 1)

end GI.Quartic.Large.Linear.Engine

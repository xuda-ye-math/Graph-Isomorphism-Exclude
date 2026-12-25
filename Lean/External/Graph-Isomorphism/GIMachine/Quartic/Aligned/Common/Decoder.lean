module

public import GIMachine.Quartic.Aligned.Common.Response

@[expose] public section

/-!
# Decoding data for a disjoint-sum action

The common solver works on the subgroup of pairs with matching top.
Its faithful permutation representation consists of two disjoint
blocks. Projection to the first block recovers the action of the first
factor, including the subgroup embedding used by the decoder.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Faithful.Linked.CommonData GI.Tables

structure Decoder where
  d : ℕ
  width : ℕ
  G : Type
  K : Type
  [src : Group G]
  [paired : Group K]
  host : Numbered d width G
  fst : K →* G
  snd : K →* G
  offset : G

attribute [instance] Decoder.src Decoder.paired

namespace Decoder

variable (c : Decoder)

abbrev base := c.width + 2
abbrev view := c.host.action
abbrev rep := c.view c.offset

def cover : c.K →* Perm (c.width + c.width) :=
  (Linked.Presented.Side.productAction c.view c.view).comp (c.fst.prod c.snd)

theorem sum_eq {m n : ℕ} (z : Factor.Column m n) :
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr z.1 z.2) =
      Factor.encodeColumn m n z := by
  apply Equiv.ext
  intro i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective i
  cases y with
  | inl p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.left z p).symm
  | inr p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.right z p).symm

theorem cover_eq (g : c.K) :
    c.cover g = Factor.encodeColumn c.width c.width
      (c.view (c.fst g),c.view (c.snd g)) :=
  sum_eq (c.view (c.fst g),c.view (c.snd g))

theorem sum_first {m n : ℕ} (z : Factor.Column m n) (i : Fin m) :
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr z.1 z.2) (Fin.castAdd n i) =
      Fin.castAdd n (z.1 i) := by
  rw [sum_eq z,Factor.left]

theorem cover_first (g : c.K) (i : Fin c.width) :
    c.cover g (Fin.castAdd c.width i) = Fin.castAdd c.width (c.view (c.fst g) i) :=
  sum_first (c.view (c.fst g),c.view (c.snd g)) i

def shift (w : GeneratorCoset c.K) :=
  Ordinary.Frame.translateAlong c.fst c.offset w

def decode (w : Answer c.K) := shrink c.host (w.map c.shift)

def decodeInput (w : Answer c.K) : Bits :=
  Driver.frame (Codec.nat.put c.width) ++
    (Driver.frame ((Codec.permutation c.width).put c.rep) ++ response c.cover w)

def decodeOutput (w : Answer c.K) : Bits :=
  response c.view (c.decode w)

theorem shifted {G H : Type} [Group G] [Group H] {d m : ℕ} (R : Numbered d m H)
    (f : G →* H) (u : H) (w : GeneratorCoset G) :
    response R.action (shrink R (some (Ordinary.Frame.translateAlong f u w))) =
      true :: ((Codec.permutation m).list.put
        (compressGenerators (w.generators.map (R.action.comp f))) ++
      (Codec.permutation m).put (R.action (f w.rep) * R.action u)) := by
  change response R.action (some
    ⟨Fibers.compress R (w.generators.map f),f w.rep * u⟩) = _
  rw [response_some,Fibers.compress_map,List.map_map,map_mul]
  rfl

theorem output_some (w : GeneratorCoset c.K) :
    c.decodeOutput (some w) =
      true :: ((Codec.permutation c.width).list.put
        (compressGenerators (w.generators.map (c.view.comp c.fst))) ++
      (Codec.permutation c.width).put (c.view (c.fst w.rep) * c.rep)) :=
  shifted c.host c.fst c.offset w

theorem output_compact (w : Answer c.K) : Compact c.width (c.decode w) :=
  shrink_compact _ _

end Decoder
end GI.RAM.Quartic.Aligned.Common

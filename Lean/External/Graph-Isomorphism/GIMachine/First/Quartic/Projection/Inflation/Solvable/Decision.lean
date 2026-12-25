module

public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Frame
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# The solver's ordered decomposition records

Each decision records the actual chosen rows or subgroup generators.
A width reduction additionally carries its block family in order.
The family can have redundant rows and repeated blocks.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Frame

open Formula Image

variable (F : Frame)

def groupWord (s : List F.N.G) := (Codec.permutation F.n).list.put (s.map F.act)

def blocks {s : List F.N.G} {k : ℕ} (B : (F.N.restrict s).Family k) :=
  Codec.nat.list.list.list.put (List.ofFn fun i => (B.block i).map F.values)

def simple : F.N.SimpleChoice → Bits
  | .base _ => [false]
  | .cut C => true :: F.rows C.rows

def decision : F.N.Decision → Bits
  | .cut C => Codec.nat.put 0 ++ F.rows C.rows
  | .commuting s _ _ => Codec.nat.put 1 ++ F.groupWord s
  | .blocks s m _ _ B => Codec.nat.put 2 ++
    (Driver.frame (F.groupWord s) ++ (Codec.nat.put m ++ F.blocks B))

variable {α : Type} {Γ : Context α} {T : α → Frame}

theorem cutWord (C : ∀ a, (T a).N.Cut)
    (hc : Word Γ (fun a => (T a).rows (C a).rows)) :
    Word Γ (fun a => (T a).decision (.cut (C a))) :=
  (Num.const Γ 0).put.append hc

theorem commutingWord (s : ∀ a, List (T a).N.G)
    (hi : ∀ a, (listGroup (s a)).index ≤ (T a).N.dimension ^ 29)
    (ha : ∀ a, ((T a).N.restrict (s a)).Abelian)
    (hs : PermList Γ (fun a => (s a).map (T a).act)) :
    Word Γ (fun a => (T a).decision (.commuting (s a) (hi a) (ha a))) :=
  (Num.const Γ 1).put.append hs

theorem blocksWord (s : ∀ a, List (T a).N.G) (m : α → ℕ)
    (ht : ∀ a, 2 ≤ m a) (hi : ∀ a, (listGroup (s a)).index ≤ m a ^ 14)
    (B : ∀ a, ((T a).N.restrict (s a)).Family ((T a).N.dimension / m a))
    (hs : PermList Γ (fun a => (s a).map (T a).act)) (hm : Num Γ m)
    (hb : Word Γ (fun a => (T a).blocks (B a))) :
    Word Γ (fun a => (T a).decision (.blocks (s a) (m a) (ht a) (hi a) (B a))) :=
  (Num.const Γ 2).put.append ((Listed.Pack.frame_word hs).append (hm.put.append hb))

end GI.RAM.First.Quartic.Inflation.Solvable.Frame

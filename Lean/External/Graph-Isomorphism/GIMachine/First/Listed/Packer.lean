module

public import GIMachine.First.Listed.Merger
public import GIMachine.First.Align.Raw
public import GIMachine.Driver.Frames

@[expose] public section

/-!
# Two stacks for a list of child permutations

The outer stack preserves the order of the listed lifts. Each inner
stack contains one selected matrix entry per child, with the last
entry on top as required by the recursive conjunction. Both stacks
use the same unary-length frame convention as the recursive driver.
-/

namespace GI.RAM.First.Listed

open GI.Faithful GI.Tables

variable {G I : Type} [Group G] {d p n m : ℕ} (R : Numbered d p G)

def wire (z : Tables.Answer G) :=
  (Payload.cosetCodec p).option.put (z.map (GeneratorCoset.project R.action))

def bundle (zs : List (Tables.Answer G)) :=
  zs.reverse.flatMap (fun z => Driver.frame (wire R z))

def trials (select : I → List (Tables.Answer G)) (l : List I) :=
  l.flatMap (fun x => Driver.frame (bundle R (select x)))

def packet (select : I → List (Tables.Answer G)) (l : List I) :=
  Codec.nat.put p ++ (Codec.nat.put l.length ++ trials R select l)

theorem bundle_cons (z : Tables.Answer G) (zs : List (Tables.Answer G)) :
    bundle R (z::zs) = bundle R zs ++ Driver.frame (wire R z) := by
  rw [bundle,List.reverse_cons,List.flatMap_append,List.flatMap_singleton]
  rfl

theorem results_eq (zs : List (Tables.Answer G)) :
    results R zs = Codec.nat.put p ++ (Codec.nat.put zs.length ++ zs.flatMap (wire R)) := by
  simp only [results,Codec.list,List.length_map,List.flatMap_map]
  rfl

variable {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}

def source (P : Layer ρ σ) (a : Fin m) (c : Fin n → Fin n → Tables.Answer G) (u : G) (l : List (σ.stabilizer a)) :=
  (Tables.Packet.columnCodec p (P.children a).points.length).list.put
    (l.map fun z => (R.action z.val,(P.children a).action.toPerm z)) ++
      (First.Blocks.raw R P a c u).encode

structure Packer where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {d p n m : ℕ}
      {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (R : Numbered d p G) (P : Layer ρ σ) (a : Fin m) (c : Fin n → Fin n → Tables.Answer G) (u : G)
      (l : List (σ.stabilizer a)) (s : State), low s → high k s →
    RunsTo (program k) (s.set 0 (source R P a c u l)) (s.set 0 (packet R (P.selected a c u) l))
      (A k * (16 + p + l.length + (First.Blocks.raw R P a c u).encode.length)^b)

end GI.RAM.First.Listed

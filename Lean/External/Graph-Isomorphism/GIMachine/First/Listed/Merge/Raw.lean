module

public import GIMachine.First.Listed.Merge.Read

@[expose] public section

/-!
# Emitting the exact uncompressed coset

Each successful branch contributes its representative translated by
the inverse of the first successful representative, followed by its
unchanged generator stream. A parallel unary tally counts all these
rows, including the identity translation of the first branch.
-/

namespace GI.RAM.First.Listed.Merge

open GI.Faithful GI.Tables Formula Restrict

def rep (p : ℕ) (v : Bits) := afterFields v.tail ((p+1)*Blocks.length v + 1)

def generators (p : ℕ) (v : Bits) := before (afterFields v.tail 1) (rep p v)

def tally (v : Bits) := if v.headD false then ones (Blocks.length v + 1) else []

def chunk (p : ℕ) (b v : Bits) :=
  if v.headD false then
    Meet.writeRow p (fun i => Blocks.delta p v b i + 1) ++ generators p v
  else []

def raw (p : ℕ) (w : Bits) :=
  let b := first p w
  if b.headD false then
    true :: ((Codec.nat.put (each p w tally).length ++ each p w (chunk p b)) ++ rep p b)
  else [false]

variable {G : Type} [Group G] {d p : ℕ} (R : Numbered d p G)
    (a b : GeneratorCoset G) (l : List (GeneratorCoset G))

theorem rep_eq : rep p (Blocks.tagged R a) = (Codec.permutation p).put (R.action a.rep) := by
  rw [rep,Blocks.tagged,Blocks.length_eq]
  change afterFields ((Codec.nat.put (a.generators.map R.action).length ++
    (a.generators.map R.action).flatMap (Codec.permutation p).put) ++
      (Codec.permutation p).put (R.action a.rep)) _ = _
  rw [List.append_assoc,after_succ]
  simpa only [List.length_map,Nat.add_zero,afterFields] using after_perms (a.generators.map R.action)
    ((Codec.permutation p).put (R.action a.rep)) 0

theorem generators_eq : generators p (Blocks.tagged R a) =
    (a.generators.map R.action).flatMap (Codec.permutation p).put := by
  rw [generators,rep_eq]
  change before (afterFields ((Codec.nat.put (a.generators.map R.action).length ++
    (a.generators.map R.action).flatMap (Codec.permutation p).put) ++
      (Codec.permutation p).put (R.action a.rep)) 1) _ = _
  rw [List.append_assoc,after_one,before_append]

theorem tally_eq : tally (Blocks.tagged R a) = ones (a.generators.length+1) := by
  rw [tally,ite_eq_left (show (Blocks.tagged R a).headD false = true from rfl),Blocks.tagged,
    Blocks.length_eq]

theorem chunk_eq : chunk p (Blocks.tagged R b) (Blocks.tagged R a) =
    ((a.rep * b.rep⁻¹ :: a.generators).map R.action).flatMap (Codec.permutation p).put := by
  rw [chunk,ite_eq_left (show (Blocks.tagged R a).headD false = true from rfl),generators_eq,
    List.map_cons,List.flatMap_cons]
  exact congrArg (· ++ _) (Meet.writeRow_eq _ _ fun i => congrArg (· + 1) (Blocks.delta_eq R a b i))

theorem count_eq : (l.flatMap fun a => tally (Blocks.tagged R a)) =
    ones (GeneratorCoset.mergeList l b.rep).length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,tally_eq,ih]
    simp only [GeneratorCoset.mergeList,List.flatMap_cons,List.length_append,List.length_cons,
      ones_add]

theorem chunks_eq : (l.flatMap fun a => chunk p (Blocks.tagged R b) (Blocks.tagged R a)) =
    ((GeneratorCoset.mergeList l b.rep).map R.action).flatMap (Codec.permutation p).put := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons,chunk_eq,ih]
    simp only [GeneratorCoset.mergeList,List.flatMap_cons,List.map_append,List.flatMap_append]

theorem raw_eq (zs : List (Answer G)) : raw p (stream R zs) =
    Meet.tag ((GeneratorCoset.merge zs).map (GeneratorCoset.project R.action)) := by
  rw [raw,first_eq,GeneratorCoset.merge]
  cases he : zs.filterMap id with
  | nil => rfl
  | cons a l =>
    change true :: ((Codec.nat.put (each p (stream R zs) tally).length ++
      each p (stream R zs) (chunk p (Blocks.tagged R a))) ++ rep p (Blocks.tagged R a)) =
      true :: ((Codec.nat.put ((GeneratorCoset.mergeList (a::l) a.rep).map R.action).length ++
      ((GeneratorCoset.mergeList (a::l) a.rep).map R.action).flatMap (Codec.permutation p).put) ++
        (Codec.permutation p).put (R.action a.rep))
    rw [each_eq R zs tally rfl,each_eq R zs (chunk p (Blocks.tagged R a)) rfl,
      he,count_eq R a,chunks_eq,rep_eq,ones_length,List.length_map]

end GI.RAM.First.Listed.Merge

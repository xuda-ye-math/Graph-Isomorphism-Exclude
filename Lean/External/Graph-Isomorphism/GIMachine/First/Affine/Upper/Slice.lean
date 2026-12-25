module

public import GIMachine.First.Restrict.Assemble

@[expose] public section

/-!
# Restricting arbitrary cells to a row orbit

The traversal can receive a matrix whose compatibility is unknown.
An empty compatible matrix on the given action provides the same
ordered roster and restricted columns. The actual entries are copied
directly from the supplied matrix, with no shortening.
-/

namespace GI.RAM.First.Affine.Upper

open GI.Tables Restrict

structure Slice where
  job : Restrict.Job
  cells : Matrix job.source.degree job.source.rows

namespace Slice

variable (y : Slice)

def source : Packet := ⟨y.job.source.degree,y.job.source.rows,y.job.source.body.1,y.cells⟩

def grid : Matrix y.job.source.degree y.job.raw.rows :=
  fun i j => y.cells (y.job.old i) (y.job.old j)

def output :=
  Codec.nat.put y.job.source.degree ++ (Codec.nat.put y.job.raw.rows ++
    (columns y.job.raw ++ (Packet.matrixCodec y.job.source.degree y.job.raw.rows).put y.grid))

theorem same_rounds (k : ℕ) :
    rounds y.source y.job.center k = rounds y.job.source y.job.center k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rounds, rounds, ih]
    rfl

theorem same_roster : roster y.source y.job.center = y.job.points :=
  y.same_rounds _

theorem same_columns : pairList y.source y.job.points = columns y.job.raw :=
  y.job.pairs

variable {G : Type} [Group G] {d p n : ℕ} (R : Faithful.Numbered d p G)
    (ρ : RightAction G (Fin n)) (c : Cells G n) (i : Fin n)

def empty : Tables.Input G where
  rows := n
  action := ρ
  cell _ _ := none
  compatible := ⟨fun _ _ _ h => False.elim h,fun _ _ _ _ _ _ _ h => False.elim h⟩

def ofCells : Slice where
  job := Job.ofInput R (empty ρ) i
  cells j k := (c j k).map (GeneratorCoset.project R.action)

def table : Packet :=
  ⟨p,n,R.gens.map (R.action.prod ρ.toPerm),fun j k => (c j k).map (GeneratorCoset.project R.action)⟩

def part : Packet :=
  let z := Roster.orbit ρ R.gens R.generated i
  table R z.action (fun j k => c (z.atRow j) (z.atRow k))

theorem source_eq : (ofCells R ρ c i).source = table R ρ c := rfl

theorem output_eq : (ofCells R ρ c i).output = (part R ρ c i).encode := by
  let z := Roster.orbit ρ R.gens R.generated i
  have he (j : z.Index) : (ofCells R ρ c i).job.old j = z.atRow j :=
    Fin.ext (atIndex_eq R (empty ρ) i j)
  have eg : (ofCells R ρ c i).grid =
      fun j k => (c (z.atRow j) (z.atRow k)).map (GeneratorCoset.project R.action) := by
    funext j k
    exact congrArg₂ (ofCells R ρ c i).cells (he j) (he k)
  rw [output, eg]
  rfl

end Slice

end GI.RAM.First.Affine.Upper

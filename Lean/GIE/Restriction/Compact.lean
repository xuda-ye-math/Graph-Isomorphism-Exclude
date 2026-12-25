module

public import GIE.Restriction.Decode
public import GIE.Restriction.Graphs

@[expose] public section

/-! # A seed coset encoded with no ambient extension or auxiliary input -/

noncomputable section
namespace GIE.Restriction

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
open GIE.Lift GIE.Closure GIE.Boundary GIE.Wire
open scoped Classical

variable {α : Type} {Γ : Context α} {n : α → ℕ}

structure SeedQuery where
  n : ℕ
  t : ℕ
  bound : 5 ≤ t
  A : Scene n
  B : Scene n
  family : Lift.Family A B t

namespace SeedQuery

variable (q : SeedQuery)

def completion : q.family.Table :=
  ⟨Completion.total q.family.rep,Completion.seed q.family.rep⟩

def task := q.family.request q.completion q.bound

/-- The masks specify the two ordered lists of seeds. Both tables in
the coset record are indexed by these slots, with no complement rows. -/
def localMaps : GeneratorCoset (Maps (amount q.A.seed)) where
  generators := q.family.generators.map fun p => small (of_generator p)
  rep := small (Completion.ordered q.family.rep)

def input := Codec.nat.put q.n ++ (Codec.nat.put q.t ++
  pair q.A.code (pair q.B.code (Candidate.record (some q.localMaps))))

theorem expand_maps {u : α → SeedQuery} (hn : Num Γ (fun i => (u i).n))
    (a : Mask Γ (fun i => (u i).A.seed)) (b : Mask Γ (fun i => (u i).B.seed))
    (w : Candidate.Known Γ (fun i => (u i).localMaps)) :
    Candidate.Known Γ (fun i => ((u i).family.ambient (u i).completion).z) := by
  let l i := (u i).family.generators
  let d i := (l i).length
  have v := mapped_entry l (fun _ p => small (of_generator p)) w.list a.count
  refine ⟨?_,expand hn a b (fun i => Completion.ordered (u i).family.rep) w.rep⟩
  exact Atom.Probe.mapTables (l := l) (fun _ => Perm.ofSubtype)
    (w.list.count.congr (fun i => List.length_map _))
    (expand (hn.liftFin d) (a.lift d) (a.lift d)
      (fun z => of_generator ((l z.1).get z.2)) v)

theorem inflate : Transform input (fun q => q.task.input) := by
  intro α Γ u h
  obtain ⟨hn,w⟩ := readNat h
  obtain ⟨ht,w⟩ := readNat w
  obtain ⟨l,w⟩ := readPair w
  obtain ⟨r,w⟩ := readPair w
  have a := Scene.visible (A := fun i => (u i).A) l
  have b := Scene.visible (A := fun i => (u i).B) r
  have f := Candidate.read (z := fun i => (u i).localMaps) a.seed.count w
  have g := Candidate.write (expand_maps (u := u) hn a.seed b.seed f)
  exact hn.put.append (ht.put.append (writePair l (writePair r g)))

theorem run {S : CoprimeSolver} (h : SubsetProgram 20 S) :
    Routine 16 SeedQuery.t input (fun q => q.task.reply (q.task.projected S)) :=
  ((Expansion.project_service h).pull task).pre inflate

end SeedQuery

end GIE.Restriction

module

public import GIE.Subsets.Input

@[expose] public section

/-! # A nonempty stage is a subgroup and a right multiplier -/

noncomputable section
namespace GIE.Subsets

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Labels GI.RAM.First.Quartic.Inflation GI.FiniteAlgebra
open GIE.Columns GIE.Transport GIE.Vectors GIE.Machine

structure Live where
  q : Request
  i : Fin q.u
  z : GeneratorCoset q.G
  eq : z.solutions = survive (ZMod q.p) q.ρ q.A.family q.B.family i.val

namespace Live

variable (y : Live)

abbrev H := listGroup y.z.generators
abbrev data := y.q.D.restrict y.z.generators
abbrev perm := y.q.ρ.comp y.H.subtype
abbrev point := y.q.ρ y.z.rep
abbrev l := compact (ZMod y.q.p) y.q.A.family (List.finRange y.q.u) y.i.val
abbrev size := y.l.length

theorem source : passes (ZMod y.q.p) y.q.A.family (List.finRange y.q.u) y.i.val :=
  (y.q.ok.safe _ y.i.isLt).1

theorem round : Round (ZMod y.q.p) y.q.A.family y.q.B.family (List.finRange y.q.u)
    y.i.val y.perm y.point := round_of_solution y.q.ρ List.mem_finRange
  y.source (y.q.ok.safe _ y.i.isLt).2 y.eq

def query := Query.fromSpace y.data
  (y.data.coprime (Fact.out : y.q.p.Prime) y.q.ok.large) (tens (ZMod y.q.p) y.size)
  y.round.linear (Round.vector (ZMod y.q.p) y.q.A.family (List.finRange y.q.u) y.i.val)
  (Round.goal (ZMod y.q.p) y.q.A.family y.q.B.family (List.finRange y.q.u) y.i.val y.point)

def input := stage y.q.input y.i.val (Solvable.reply y.q.D.embedding (some y.z))

def update (S : CoprimeSolver) :=
  let a := higher S y.q.D y.q.ρ y.q.A.family y.q.B.family y.q.ok y.i.val y.i.isLt y.z y.eq
  Solvable.reply y.q.D.embedding (a.answer.map (Fiber.place y.H.subtype y.z.rep))

end Live

variable {α : Type} {Γ : Context α} {y : α → Live}

structure Active (Γ : Context α) (y : α → Live) : Prop where
  original : Read Γ (fun i => (y i).q)
  index : Num Γ (fun i => (y i).i.val)
  restricted : Present Γ (fun i => (y i).data)
  rep : Scan.Table Γ (fun i => (y i).q.D.embedding (y i).z.rep)

theorem active (w : Word Γ (fun i => (y i).input)) : Active Γ y := by
  obtain ⟨a,b,c⟩ := readStage w
  have h := read (x := fun i => (y i).q) b
  obtain ⟨m,r⟩ := Solvable.parts (fun i => (y i).q.D.embedding) (fun i => some (y i).z)
    h.group.degree c
  refine ⟨h,a,⟨h.group.param,h.group.degree,?_⟩,r⟩
  exact Word.congr m fun i => congrArg (Codec.permutation _).list.put
    ((y i).q.D.restrict_images _).symm

namespace Active

variable (h : Active Γ y)
include h

theorem names : Written Γ (fun i => (y i).l) :=
  trimmed (A := fun i => (y i).q.A) h.original.prime h.original.size h.original.left h.index

theorem point : Scan.Table Γ (fun i => (y i).point) :=
  second_table (D := fun i => (y i).q.D) (ρ := fun i => (y i).q.ρ)
    h.original.group h.original.size h.original.positions (fun i => (y i).z.rep) h.rep

theorem actions :
    Scan.Table (Γ.bindFin fun i => (y i).data.gens.length)
      (fun z => (y z.1).perm ((y z.1).data.gens.get z.2)) := by
  let n i := (y i).data.gens.length
  have a := h.original.liftFin n
  have b := second_table (Γ := Γ.bindFin n) (G := fun z => (y z.1).q.G) (D := fun z => (y z.1).q.D) (ρ := fun z => (y z.1).q.ρ)
    a.group a.size a.positions (fun z => ((y z.1).data.gens.get z.2).val)
    (mapped_entry (fun i => (y i).data.gens) (fun i => (y i).data.embedding)
      h.restricted.perms h.restricted.degree)
  exact b

end Active

end GIE.Subsets

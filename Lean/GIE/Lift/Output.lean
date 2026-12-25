module

public import GIE.Lift.Request

@[expose] public section

/-! # Building the lifted coset without a permutation enumeration -/

noncomputable section
namespace GIE.Lift

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Occurrences GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}

namespace Live

def input (a : Live) := pair a.b.input (Candidate.record (some a.z))

theorem lifted {x : α → Live} (b : Batch.Visible Γ (fun i => (x i).b))
    (a : Candidate.Known Γ (fun i => (x i).z)) :
    PermList Γ (fun i => (x i).group.lifts) := by
  let l i := asMembers (listGroup (x i).z.generators) (x i).z.generators rfl
  let d i := (l i).length
  have e : PermList Γ (fun i => (l i).map (fun g => g.val)) := by
    apply Word.congr a.list
    intro i
    congr 1
    symm
    simp only [l,asMembers,List.map_map]
    exact (List.attach_map_val (l := (x i).z.generators) (f := id)).trans (List.map_id _)
  have h := mapped_entry l (fun _ g => g.val) e b.size
  have p := (board b.size b.left).lift d
  exact Atom.Probe.mapTables (l := l) (fun i => (x i).group.numbered)
    (e.count.congr fun _ => List.length_map _)
    (lift_word (fun z => (x z.1).group.each ((l z.1).get z.2)) (b.size.liftFin d) p p
      (compare (b.size.liftFin d) (b.width.liftFin d) (b.left.lift d) (b.left.lift d) h))

theorem output : Transform input (fun a => Candidate.word (some a.answer)) := by
  intro α Γ x w
  obtain ⟨r,s⟩ := readPair w
  have b := Batch.visible (x := fun i => (x i).b) r
  have a := Candidate.read (z := fun i => (x i).z) b.size s
  have h := board b.size b.left
  have j := lift_word (fun i => (x i).group.based) b.size h (board b.size b.right)
    (compare b.size b.width b.left b.right a.rep)
  exact Candidate.compressed (a := fun i =>
    (x i).group.candidate ((by decide : 1 ≤ 5).trans (x i).b.bound) (x i).small)
    b.size ⟨PermList.append (lifted (x := x) b a) (kernel_word b.size b.degree h),j⟩

end Live

end GIE.Lift

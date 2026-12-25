module

public import GIE.Boundary.Read

@[expose] public section

/-! # Projecting generators, representatives and empty answers -/

noncomputable section
namespace GIE.Boundary

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Occurrences GIE.Pasting GIE.Closure

variable {A B : ∀ i, Mark (n i)}

theorem read_projection (hn : Num Γ n) (hb : Num Γ b) (a : Mask Γ A) (c : Mask Γ B)
    (d : ∀ i, Projection (A i) (B i) (b i)) (h : Candidate.Known Γ (fun i => (d i).z)) :
    Candidate.Known Γ (fun i => (d i).result) := by
  let v i := (d i).generators.length
  have l : PermList Γ (fun i => (d i).generators.map (d i).K.subtype) := by
    apply Word.congr h.list
    intro i
    congr 1
    symm
    simp only [Projection.generators,asMembers,List.map_map]
    exact (List.attach_map_val (l := (d i).z.generators) (f := id)).trans (List.map_id _)
  refine ⟨?_,restrict_table hn hb a c h.rep (fun i => (d i).root) (fun i => (d i).bound)⟩
  have p := mapped_entry (fun i => (d i).generators) (fun i => (d i).K.subtype) l hn
  exact Atom.Probe.mapTables (l := fun i => (d i).generators) (fun i => (d i).hom)
    (l.count.congr fun _ => List.length_map _)
    (restrict_table (hn.liftFin v) (hb.liftFin v) (a.lift v) (a.lift v) p
      (fun z => (d z.1).each ((d z.1).generators.get z.2)) (fun z => (d z.1).bound))

structure Image (n b : ℕ) where
  left : Mark n
  right : Mark n
  bound : amount left ≤ b
  source : Candidate.Result n
  good : ∀ p ∈ answers source, MapsTo left right p

namespace Image

variable {u v : ℕ} (x : Image u v)

def live (z : GeneratorCoset (Maps u)) (e : x.source = some z) :
    Projection x.left x.right v := ⟨x.bound,z,fun p h => x.good p (e ▸ h)⟩

def result : Candidate.Result v :=
  match e : x.source with
  | none => none
  | some z => some (x.live z e).result

theorem none_case (h : x.source = none) : x.result = none := by unfold result; split <;> simp_all

theorem some_case {z} (h : x.source = some z) : x.result = some (x.live z h).result := by
  unfold result
  split
  · simp_all
  · rename_i v e
    obtain rfl := Option.some.inj (e.symm.trans h)
    rfl

theorem exact {r : Maps v} : r ∈ answers x.result ↔
    ∃ g ∈ answers x.source, Shows x.left x.right g r := by
  cases e : x.source with
  | none =>
    rw [x.none_case e]
    exact ⟨fun h => h.elim,fun ⟨_,h,_⟩ => h.elim⟩
  | some z =>
    rw [x.some_case e]
    exact (x.live z e).exact

theorem word {f : ∀ i, Image (n i) (b i)}
    (hn : Num Γ n) (hb : Num Γ b) (a : Mask Γ (fun i => (f i).left))
    (c : Mask Γ (fun i => (f i).right)) (h : Word Γ (fun i => Candidate.record (f i).source)) :
    Word Γ (fun i => Candidate.record (f i).result) := by
  let P i := (f i).source = none
  apply cases_word (Candidate.absent (r := fun i => (f i).source) h)
  · exact (Word.bit _ false).congr fun i => by rw [(f i.val).none_case i.2]; rfl
  · let k := @Subtype.val α (fun i => ¬P i)
    let z (i : {i // ¬P i}) := (f (k i)).source.get (Option.ne_none_iff_isSome.mp i.2)
    have e (i : {i // ¬P i}) : (f (k i)).source = some (z i) := (Option.some_get _).symm
    have u := Candidate.read (z := z) (hn.reindex k) ((h.reindex k).congr fun i =>
      congrArg Candidate.record (e i))
    have y := read_projection (A := fun i => (f (k i)).left) (B := fun i => (f (k i)).right)
      (hn.reindex k) (hb.reindex k) (Word.reindex a k) (Word.reindex c k)
      (fun i => (f (k i)).live (z i) (e i)) u
    exact (Candidate.write y).congr fun i => congrArg Candidate.record
      ((f (k i)).some_case (e i)).symm

end Image

end GIE.Boundary

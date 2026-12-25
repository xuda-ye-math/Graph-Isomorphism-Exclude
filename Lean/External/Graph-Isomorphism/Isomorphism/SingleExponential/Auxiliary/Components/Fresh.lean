module

public import Isomorphism.SingleExponential.Auxiliary.Components.Next
public import Isomorphism.SingleExponential.Auxiliary.Components.Lift
public import Isomorphism.SingleExponential.Auxiliary.Components.Read
public import GIMachine.First.Quartic.Projection.Inflation.Solvable.Reply
public import GIMachine.Window.Canonical

@[expose] public section

/-!
# Serializing a normalized entry

The input coset is the only information required from the frame.
Compress its subgroup generators in the inherited numbering. The
recomputed lifts at those positions and at the tail come from the
original packet, even when no position is shared by the two lists.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double

open First.Quartic.Inflation

namespace Read

variable {α : Type} {Γ : Formula.Context α} {e : α → Entry}
    (h : Read Γ e) (hd : Num Γ (fun i => (e i).degree))
    (P : ∀ i, Family (e i).F (e i).G (e i).W)
    (hp : Word Γ (fun i => (e i).matrix ((e i).listed.map fun g => ((P i).lift g).val)))

include h hd hp in
theorem evaluated (g : ∀ i, (e i).G) (hg : Scan.Table Γ (fun i => (e i).u (g i))) :
    Word Γ (fun i => (e i).vector ((e i).evaluated (P i) (g i)).val) :=
  Lift.evaluate (fun i => (e i).u) (fun i => (e i).faithful) P (fun i => (e i).listed)
    h.algebra hd h.labels hp g hg

include h hd hp in
theorem evaluations {I : α → Type} (l : ∀ i, List (I i)) (f : ∀ i, I i → (e i).G)
    (hl : PermList Γ (fun i => (l i).map fun t => (e i).u (f i t))) :
    Word Γ (fun i => (e i).matrix ((l i).map fun t => ((e i).evaluated (P i) (f i t)).val)) := by
  let n := fun i => (l i).length
  apply Elimination.map_rows (cs := fun i => (e i).columns) (l := l) _
    (hl.count.congr fun _ => List.length_map _)
  exact evaluated (e := e ∘ Sigma.fst) (h.liftFin n) (hd.liftFin n) (fun z => P z.1)
    (hp.liftFin n) (fun z => f z.1 ((l z.1).get z.2))
    (Atom.Probe.entries (l := l) (f := fun i t => (e i).u (f i t)) hl hd)

include h hd in
theorem translated (g : ∀ i, (e i).G) (hg : Scan.Table Γ (fun i => (e i).u (g i))) :
    Word Γ (fun i => (e i).vector (((e i).evaluated (e i).R (g i)).val * (e i).y.val *
      (((e i).evaluated (e i).P (g i))⁻¹).val)) := by
  let p := fun i => (e i).evaluated (e i).P (g i)
  let r := fun i => (e i).evaluated (e i).R (g i)
  have right := BasisRAM.inverse h.algebra p (h.evaluated hd _ h.pLifts g hg)
  have left := h.algebra.mul (fun i => (r i).val) (fun i => (e i).y.val)
    (h.evaluated hd _ h.rLifts g hg) h.target
  exact h.algebra.mul _ _ left right

variable {p : α → Pending} (f : ∀ i, (p i).Frame)

theorem next_labels (hd : Num Γ (fun i => (p i).e.degree))
    (hl : PermList Γ (fun i => (f i).l.map (p i).e.u)) :
    PermList Γ (fun i => ((p i).next (f i)).listed.map ((p i).next (f i)).u) := by
  let w := fun i => (p i).next (f i)
  have hh : PermList Γ (fun i => (w i).gens.map (w i).u) := by
    apply Word.congr hl
    intro i
    dsimp only
    rw [← (f i).local_map]
    exact congrArg (Codec.permutation (p i).e.degree).list.put
      (List.map_map (f := (f i).K.subtype) (g := (p i).e.u) (l := (f i).localList))
  apply Word.congr (hh.compressed hd)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Window.compress_map (w i).u (w i).faithful (w i).read.D.correct groupMember_spec _)

set_option maxHeartbeats 400000 in
theorem next (h : Read Γ (fun i => (p i).e)) (hd : Num Γ (fun i => (p i).e.degree))
    (hf : Word Γ (fun i => Solvable.reply (p i).e.u (some ⟨(f i).l,(f i).z⟩))) :
    Read Γ (fun i => (p i).next (f i)) := by
  obtain ⟨hl,hz⟩ := Solvable.parts (fun i => (p i).e.u) (fun i => some ⟨(f i).l,(f i).z⟩) hd hf
  have labels := next_labels f hd hl
  let l := fun i => ((p i).next (f i)).listed
  let inc := fun i => (f i).K.subtype
  exact ⟨h.prime,h.table,h.source,h.translated hd (fun i => (f i).z) hz,
    h.space,h.right,h.left,h.first,h.second,labels,
    h.evaluations hd _ h.pLifts l (fun i => inc i) labels,
    h.evaluations hd _ h.rLifts l (fun i => inc i) labels⟩

end Read
end GI.RAM.Auxiliary.SingleExponential.Components

module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Scheme.Basis

@[expose] public section

/-!
# Constructing the exact profile from the physical inputs

The depth-first tree machine is driven by the measured key, active
count and mass. No encoded size of the finished scheme is needed.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Plan

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelScheme
open GI.Tables GI.Tables.Label GI.Tables.Fixed
open GI.Faithful (Numbered)
open GI.RAM.First.Labels

namespace Initial

variable {α : Type} {Γ : Context α} {p : α → Problem}

theorem roster (h : Known Γ p) : SetWord Γ (fun i => (p i).A) := by
  let n := fun i => (p i).n
  apply SetWord.make h.n
  apply (((h.mask.liftFin n).drop (Num.finIndex Γ n)).iteTop (Word.bit _ true)
    (Word.const _ [])).length.congr
  intro z
  have hz : z.2.val < (List.ofFn fun j => decide (j ∈ (p z.1).A)).length := by
    rw [List.length_ofFn]
    exact z.2.isLt
  rw [List.headD_eq_head?_getD,List.head?_drop,List.getElem?_eq_getElem hz]
  simp only [List.getElem_ofFn,Fin.eta,Option.getD_some,decide_eq_true_eq]
  split
  · exact (bit_true ‹_›).symm
  · exact (bit_false ‹_›).symm

theorem threshold (h : Known Γ p) : Num Γ (fun i => (basis (p i)).threshold) := by
  apply (Num.iteEq h.mode (Num.const Γ 0) (Num.const Γ 0)
    (Num.iteEq h.mode (Num.const Γ 3) h.width h.n)).congr
  exact fun i => (Rule.threshold_eq (p i).z.mode).symm

theorem visible (h : Known Γ p) : PieceData Γ (fun i => part (p i)) :=
  ⟨SharedData.read ((threshold h).put.append (h.cap.put.append h.shared)),
    roster h,h.actors,h.gens⟩

private theorem square {k : α → ℕ} (h : Num Γ k) :
    Num Γ (fun i => k i ^ 2) := (h.mul h).congr (fun _ => (pow_two _).symm)

theorem capacity (h : PieceData Γ (fun i => part (p i))) :
    Num Γ (fun i => (basis (p i)).k) :=
  (((square h.seen.points.size).add h.seen.limit).add h.actors.length).add h.common.length

theorem room (h : PieceData Γ (fun i => part (p i))) :
    Num Γ (fun i => (basis (p i)).room) := by
  have hs := (readNat (readNat h.seen.wire).2).2.length
  have hn := h.seen.points.degree
  have hg := Atom.Probe.space_num h.seen.points.size (capacity h)
  exact (Num.const Γ 32).mul
    ((((((hs.add h.seen.threshold).add h.seen.limit).add hn).add (Num.const _ 1)).add
      (hn.mul hn)).add hg)

theorem serialize (h : Known Γ p) : Word Γ (fun i => output (p i)) := by
  have v := visible h
  have mass := (square v.active.card).mul (square v.occupied.card)
  have answer := Tree.compute WorkItem.valid WorkItem.ready (fun i => initial (p i))
    (v.key false) v.active.card mass (room v)
  exact answer.congr (fun i => initial_eq (p i))

end Initial

end GI.Quartic.TableRAM.Primitive.Labelled.Plan


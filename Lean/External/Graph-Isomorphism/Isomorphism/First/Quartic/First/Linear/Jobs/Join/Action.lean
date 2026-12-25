module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Join.Joint
public import GIMachine.First.Atom.Lift.Result

@[expose] public section

/-!
# Reading a joint action on arbitrary elements of the cover

The two generator lists are aligned before compression. Paired lifting
therefore transfers any further cover permutation to the joint action.
Reading the appended points recovers the subgroup permutation on the
blocks even when a generator chosen by compression occurs several times.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.Join

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful

namespace Query

variable (q : Query)

abbrev carrier := cover q.child.frame
abbrev orbit := q.child.problem.onBlocks q.a.system

end Query

namespace Data

variable {α β : Type} {Γ : Context α} {Δ : Context β} {X : α → Query}
    (h : Data Γ X)

include h

theorem pull (e : β → α) (r : Γ.Key → Δ.Key) (hr : ∀ j b, Δ.val (r j) b = Γ.val j (e b)) :
    Data Δ (fun b => X (e b)) :=
  of_word (h.word.pull e r hr)

theorem transfer (l : ∀ a, List (X a).child.frame.G)
    (hl : PermList Γ (fun a => (l a).map (X a).carrier)) :
    PermList Γ (fun a => (l a).map (X a).joint) :=
  Atom.Lift.transfer (fun a => (X a).carrier) (fun a => (X a).joint)
    (fun a => (X a).child.frame.numberedDomain.faithful) (fun a => (X a).child.frame.gens)
    l (fun a => (X a).child.frame.generated) h.parent.degree h.jointDegree
    h.parent.columns.gens h.jointList hl

theorem jointAt (g : ∀ a, (X a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (X a).carrier (g a))) :
    Scan.Table Γ (fun a => (X a).joint (g a)) := by
  have hs := h.transfer (fun a => [g a]) ((PermList.empty _).cons hg)
  exact hs.get h.jointDegree (i := fun _ => ⟨0,by simp⟩) (Num.const _ 0)

theorem blocksAt (g : ∀ a, (X a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (X a).carrier (g a))) :
    Scan.Table Γ (fun a => (X a).blockPerm (g a)) := by
  let n := fun a => (X a).count
  have ht := h.parent.topDegree.liftFin n
  have v := (h.jointAt g hg).liftFin n
  apply Scan.table h.count
  apply ((v.apply (j := fun z => Fin.natAdd (X z.1).child.top z.2)
    (ht.add (Num.finIndex Γ n))).sub ht).congr
  rintro ⟨a,i⟩
  change ((X a).joint (g a) (Fin.natAdd (X a).child.top i)).val - (X a).child.top = _
  rw [← Query.joint_eq,Lift.right,Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem move (g : ∀ a, (X a).child.frame.G)
    (hg : Scan.Table Γ (fun a => (X a).carrier (g a)))
    (i : ∀ a, (X a).a.labels) (hi : Num Γ (fun a => label (X a).a (i a))) :
    Num Γ (fun a => label (X a).a ((X a).orbit.act (i a) (g a))) := by
  have u := ((h.blocksAt g hg).inv h.count).apply (j := fun a => (X a).orderIndex (i a)) hi
  apply u.congr
  intro a
  change (((X a).blockPerm (g a))⁻¹ ((X a).orderIndex (i a))).val = _
  rw [Query.inverse_action,(X a).orderIndex.symm_apply_apply]

theorem columns (valid : ∀ a, (X a).a.gate) :
    Scan.Batch Γ (fun a => (projected (X a).a (valid a)).body.1) := by
  let ps := fun a => (projected (X a).a (valid a)).body.1
  have first : PermList Γ (fun a => (ps a).map Prod.fst) := by
    apply Word.congr h.numbered
    intro a
    simp only [ps,projected,Tables.Input.packet,List.map_map]
    rfl
  apply Atom.Lift.pack h.jointDegree h.count first
  let n := fun a => (ps a).length
  let D := Γ.bindFin n
  let k := fun z : Σ a, Fin (n a) => (X z.1).count
  have f := Atom.Probe.entries (l := ps) (f := fun _ => Prod.fst) first h.jointDegree
  have top := (h.parent.topDegree.liftFin n).liftFin k
  apply Atom.Probe.mapTables (l := ps) (fun _ => Prod.snd)
    (Atom.Probe.count (l := ps) (f := fun _ => Prod.fst) first)
  apply Scan.table (h.count.liftFin n)
  apply (((f.liftFin k).apply (j := fun z => Fin.natAdd (X z.1.1).child.top z.2)
    (top.add (Num.finIndex D k))).sub top).congr
  rintro ⟨⟨a,u⟩,i⟩
  obtain ⟨x,rfl⟩ := (X a).orderIndex.surjective i
  have he := projected_generator (X a).a (valid a) ((ps a).get u) (List.get_mem _ u) x
  exact (congrArg (fun y => y.val - (X a).child.top) he).trans (Nat.add_sub_cancel_left _ _)

end Data
end GI.Quartic.Large.Linear.Jobs.Join

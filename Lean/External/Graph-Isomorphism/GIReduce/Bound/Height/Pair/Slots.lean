module

public import GIReduce.Bound.Height.Pair.Top

@[expose] public section

/-!
# The two copies of the occupied slots

Points and slots use the same left and right convention. Ordered
enumeration of the image of the owner map supplies the finitely
numbered slot domain, also for the empty point set.
-/

namespace GI.Faithful.Ordinary.Frame

variable {d : ℕ} {j : Internal d} (F : Frame j)

abbrev Both := ↥F.occupied ⊕ ↥F.occupied

def pairedCount := F.occupied.card + F.occupied.card

theorem paired_count : F.pairedCount ≤ j.degree+j.degree :=
  Nat.add_le_add F.occupied_count F.occupied_count

def numbering : F.Both ≃ Fin F.pairedCount :=
  let e := (F.occupied.orderIsoOfFin rfl).toEquiv.symm
  (e.sumCongr e).trans finSumFinEquiv

def bothSlots : F.PairedGroup →* Equiv.Perm F.Both :=
  (Equiv.Perm.sumCongrHom _ _).comp
    ((F.occupiedSlots.comp F.readLeft).prod (F.occupiedSlots.comp F.readRight))

theorem both_trivial : F.pairedKernel ≤ F.bothSlots.ker := by
  intro g hg
  have hl := MonoidHom.mem_ker.mp (F.occupied_trivial ((F.pairedKernel_iff g).mp hg).1)
  have hr := MonoidHom.mem_ker.mp (F.occupied_trivial ((F.pairedKernel_iff g).mp hg).2)
  change (Equiv.Perm.sumCongrHom _ _) (F.occupiedSlots (F.readLeft g),
    F.occupiedSlots (F.readRight g)) = _
  rw [hl,hr]
  exact map_one _

def pairedSlots : F.PairedGroup →* Equiv.Perm (Fin F.pairedCount) :=
  F.numbering.permCongrHom.toMonoidHom.comp F.bothSlots

theorem paired_trivial : F.pairedKernel ≤ F.pairedSlots.ker := by
  intro g hg
  exact (congrArg F.numbering.permCongrHom (MonoidHom.mem_ker.mp (F.both_trivial hg))).trans
    (map_one _)

def pairedOwner : Fin (j.degree+j.degree) → Fin F.pairedCount :=
  F.numbering ∘ Sum.map F.position F.position ∘ finSumFinEquiv.symm

theorem paired_apply (g : F.PairedGroup) (u : Fin j.degree ⊕ Fin j.degree) :
    g.val (finSumFinEquiv u) =
      finSumFinEquiv (Sum.map (F.readLeft g).val (F.readRight g).val u) := by
  rw [← F.readPair_action g]
  change (finSumFinEquiv.permCongr
    (Equiv.sumCongr (F.readLeft g).val (F.readRight g).val)) (finSumFinEquiv u) = _
  rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
  cases u <;> rfl

theorem paired_owner (u : Fin j.degree ⊕ Fin j.degree) :
    F.pairedOwner (finSumFinEquiv u) = F.numbering (Sum.map F.position F.position u) :=
  congrArg (F.numbering ∘ Sum.map F.position F.position) (finSumFinEquiv.symm_apply_apply u)

theorem paired_slot (g : F.PairedGroup) (i : F.Both) :
    F.pairedSlots g (F.numbering i) = F.numbering (F.bothSlots g i) :=
  congrArg (F.numbering ∘ F.bothSlots g) (F.numbering.symm_apply_apply i)

theorem paired_equivariant (g : F.PairedGroup) (y : Fin (j.degree+j.degree)) :
    F.pairedOwner (g.val y) = F.pairedSlots g (F.pairedOwner y) := by
  obtain ⟨u,rfl⟩ := (finSumFinEquiv (m := j.degree) (n := j.degree)).surjective y
  rw [F.paired_apply,F.paired_owner,F.paired_owner,F.paired_slot]
  cases u with
  | inl x => exact congrArg (F.numbering ∘ Sum.inl) (F.position_eq (F.readLeft g) x)
  | inr x => exact congrArg (F.numbering ∘ Sum.inr) (F.position_eq (F.readRight g) x)

end GI.Faithful.Ordinary.Frame

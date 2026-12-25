module

public import GIMachine.Quartic.Aligned.Common.View
public import GIMachine.First.Factor.Batch

@[expose] public section

/-!
# Transport of ordered generator lists

Subgroup embedding forgets the membership proof attached to a list.
Compression commutes with every faithful action. These facts identify
the generator list of a request exactly, including repetitions and order.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful GI.Tables GI.Service

variable {G H : Type} [Group G] [Group H] {d m n : ℕ}

theorem viewed_list (D : Subgroup G) (l : List G) (hl : listGroup l = D)
    (f : G →* H) : (fullList D l hl).map (f.comp D.subtype) = l.map f :=
  (List.map_map (l := liftList D l hl.le) (f := D.subtype) (g := f)).symm.trans
    (congrArg (List.map f) (liftList_map _ _ _))

theorem reduced_list (M : Numbered d m G) (f : G →* H)
    (hf : Function.Injective f) :
    M.reduced.gens.map f = compressGenerators (M.gens.map f) := by
  let := M.injective.decidableEq
  exact (Window.compress_map f hf M.domain.member_iff groupMember_spec M.gens).symm

theorem subgroup_list (M : Numbered d m G) (D : Subgroup G) (l : List G)
    (hl : listGroup l = D) :
    (M.subgroup D l hl).gens.map (M.subgroup D l hl).action = l.map M.action :=
  viewed_list D l hl M.action

theorem paired_list (M : Numbered d m G) (N : Numbered d n H) (D : Subgroup (G × H))
    (l : List (G × H)) (hl : listGroup l = D) :
    let L := ((M.product N).subgroup D l hl).reduced
    L.gens.map L.action = compressGenerators
      ((l.map (M.action.prodMap N.action)).map (Factor.encodeColumn m n)) := by
  let R := (M.product N).subgroup D l hl
  change R.reduced.gens.map R.action = _
  rw [reduced_list R R.action R.injective,subgroup_list (M.product N) D l hl,List.map_map]
  apply congrArg compressGenerators
  apply List.map_congr_left
  intro g _
  let z := M.action.prodMap N.action g
  change finSumFinEquiv.permCongr (Equiv.Perm.sumCongr z.1 z.2) =
    Factor.encodeColumn m n z
  apply Equiv.ext
  intro i
  obtain ⟨y,rfl⟩ := finSumFinEquiv.surjective i
  cases y with
  | inl p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.left z p).symm
  | inr p =>
    rw [Equiv.permCongr_apply,Equiv.symm_apply_apply]
    exact (Factor.right z p).symm

end GI.RAM.Quartic.Aligned.Common

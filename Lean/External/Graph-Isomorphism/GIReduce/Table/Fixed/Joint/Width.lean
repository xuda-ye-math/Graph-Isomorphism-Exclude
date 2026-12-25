module

public import GIReduce.Table.Fixed.Joint.Sparse
public import GITheory.Table.Fixed.SmallSimple
public import GITheory.Group.Services.FactorList

@[expose] public section

/-!
# Numerical properties of any supplied factor coordinates

The number of factors is intrinsic. The image of each individual
factor belongs to the same class of simple groups as the original
base. The numerical estimates thus apply to coordinates chosen by
an algorithm independently of the existential short-power proof.
-/

namespace GI.Tables.Fixed.Joint.Section

open GI.ChiefStep GI.MinimalNormal

variable {H T : Type} [Group H] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {s d a N : ℕ} (x : Section d s H) (f : sectionGroup x.B x.U ≃* (Fin a → T))

include f in
theorem width (hs : Factor.ShortPower x.B x.U N) : a ≤ 3 * Nat.clog 2 N := by
  obtain ⟨U,_,_,_,b,_,hb,⟨g⟩⟩ := hs
  have h (i : Fin a) : ∃ j, factorAt g j = factorAt f i :=
    (factorAt_iff g _).mpr ((factorAt_iff f _).mp ⟨i,rfl⟩)
  have hi : Function.Injective (fun i => (h i).choose) := by
    intro i j he
    apply factorAt_injective f
    exact (h i).choose_spec.symm.trans
      ((congrArg (factorAt g) he).trans (h j).choose_spec)
  have hn := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin,Fintype.card_fin] at hn
  exact hn.trans hb

omit [Group.IsPerfect T] in
include f in
theorem embeds (ha : 1 ≤ a) : EmbedsSym d T := by
  have hg := GammaHat.of_surjective (QuotientGroup.mk' x.B)
    (QuotientGroup.mk'_surjective x.B) x.base.classBound
  have hf := GammaHat.of_surjective f.toMonoidHom f.surjective
    (hg.subgroup (sectionGroup x.B x.U))
  let i : Fin a := ⟨0,ha⟩
  exact (GammaHat.of_surjective (Pi.evalMonoidHom (fun _ : Fin a => T) i)
    (fun t => ⟨fun _ => t,rfl⟩) hf).simple

end GI.Tables.Fixed.Joint.Section

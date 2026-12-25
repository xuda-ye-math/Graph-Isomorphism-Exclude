module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LetterTarget
public import GITheory.Vector.Source.Atoms.Extension

@[expose] public section

/-!
# Extending the retained tuple by the identity

The extension of a single even atom permutation is even. The whole
extension is the product of these coordinate extensions. Its letter
images can be obtained one at a time from the tuple.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open GI.Vector.Source.Atoms Equiv

variable {m : ℕ} (B : Fin 4 → Finset (Fin m)) (t : Product B)

private def extend : (∀ c : Color, Perm (Atom B c)) →* Perm (Fin m) :=
  Perm.ofSubtype.comp ((unionEquiv B).permCongrHom.toMonoidHom.comp
    (Perm.sigmaCongrRightHom (β := Atom B)))

private theorem extend_single (c : Color) (g : Perm (Atom B c)) :
    extend B (Pi.mulSingle c g) = Perm.ofSubtype g := by
  apply Perm.ext
  intro x
  let a : Ambient B := (Pi.mulSingle c g,1)
  change plain B a x = _
  by_cases hx : x ∈ letters B
  · let i : Color := ⟨pattern B x,(mem_letters B _).mp hx⟩
    let y : Atom B i := ⟨x,rfl⟩
    rw [show plain B a x = _ from plain_atom B a i y]
    change ((Pi.mulSingle c g : ∀ j : Color, Perm (Atom B j)) i y).val = _
    by_cases hi : i = c
    · have he : ∀ j : Color, j = c → ∀ u : Atom B j,
          ((Pi.mulSingle c g : ∀ j : Color, Perm (Atom B j)) j u).val = Perm.ofSubtype g u.val := by
        rintro _ rfl u
        rw [Pi.mulSingle_eq_same,Perm.ofSubtype_apply_coe]
      exact he i hi y
    rw [Pi.mulSingle_eq_of_ne hi,Perm.ofSubtype_apply_of_not_mem g
      (show pattern B x ≠ c.val from fun e => hi (Subtype.ext e))]
    rfl
  rw [plain_out B a x hx,Perm.ofSubtype_apply_of_not_mem g
    (show pattern B x ≠ c.val from fun e => hx ((mem_letters _ _).mpr (e.symm ▸ c.property)))]

abbrev extendTuple : Perm (Fin m) := plain B (fill B t,1)

theorem extendTuple_even : extendTuple B t ∈ alternatingGroup (Fin m) := by
  change fill B t ∈ (alternatingGroup (Fin m)).comap (extend B)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro c
  rw [Subgroup.mem_comap,extend_single,Perm.mem_alternatingGroup,Perm.sign_ofSubtype]
  exact fill_sign B t c

theorem extendTuple_apply (x : Fin m) : extendTuple B t x = letterTarget B t x := by
  by_cases hx : x ∈ letters B
  · let c : Color := ⟨pattern B x,(mem_letters B _).mp hx⟩
    let y : Atom B c := ⟨x,rfl⟩
    exact (plain_atom B (fill B t,1) c y).trans (target_atom B t c y).symm
  have hn : keepLetter B x = none := by
    cases h : keepLetter B x with
    | none => rfl
    | some y =>
      obtain ⟨c,hc,_⟩ := (kept B x).mp (by rw [h]; rfl)
      exact False.elim (hx ((mem_letters _ _).mpr (hc.symm ▸ c.property)))
  rw [extendTuple,plain_out B _ x hx,letterTarget,hn]
  rfl

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

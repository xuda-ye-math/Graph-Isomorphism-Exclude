module

public import GITheory.Vector.Source.Atoms.Section
public import GITheory.Vector.Source.Atoms.Retained

@[expose] public section

/-! # Extending an independent family of even atom permutations needs no parity correction -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native.ExactAction

open Equiv GI.Vector.Source.Atoms
variable {Ω : Type} [DecidableEq Ω] (B : Fin 4 → Finset Ω)

def extendAtoms : (∀ c : Color, Perm (Atom B c)) →* Perm Ω :=
  Perm.ofSubtype.comp ((unionEquiv B).permCongrHom.toMonoidHom.comp (Perm.sigmaCongrRightHom (Atom B)))

theorem extend_single (c : Color) (a : Perm (Atom B c)) :
    extendAtoms B (Pi.mulSingle c a) = Perm.ofSubtype a := by
  apply Perm.ext
  intro x
  change plain B (Pi.mulSingle c a,1) x = _
  by_cases h : pattern B x = c.val
  · rw [Perm.ofSubtype_apply_of_mem a h]
    exact (plain_atom B (Pi.mulSingle c a,1) c ⟨x,h⟩).trans (by simp)
  rw [Perm.ofSubtype_apply_of_not_mem a h]
  by_cases hx : x ∈ letters B
  · let d : Color := ⟨pattern B x,(mem_letters B x).mp hx⟩
    have hd : d ≠ c := fun e => h (congrArg Subtype.val e)
    exact (plain_atom B (Pi.mulSingle c a,1) d ⟨x,rfl⟩).trans (by
      dsimp only
      rw [Pi.mulSingle_eq_of_ne hd]
      rfl)
  exact plain_out B _ x hx

variable [Fintype Ω]

theorem extend_even (f : ∀ c : Color, Perm (Atom B c)) (hf : ∀ c, Perm.sign (f c) = 1) :
    Perm.sign (plain B (f,1)) = 1 := by
  change f ∈ (alternatingGroup Ω).comap (extendAtoms B)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro c
  rw [Subgroup.mem_comap,extend_single,Perm.mem_alternatingGroup,Perm.sign_ofSubtype]
  exact hf c

theorem recover_product (t : Product B) (xs : List Ω) :
    recover B xs (fill B t,1) = plain B (fill B t,1) := by
  rw [recover,ite_eq_left (extend_even B _ (fill_sign B t))]

end GI.LogSquared.Coordinates.Native.ExactAction
end

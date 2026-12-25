module

public import GITheory.Vector.Source.Atoms.Observe
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# Independent alternating groups on retained atoms

Extension by the identity sends every even permutation of a single atom
to the quadruple stabilizer. Their formal images give the full product.
The inverse of the retained equivalence fills all omitted atoms by the
identity, with no choice of representatives.
-/

namespace GI.Vector.Source.Atoms

open Equiv

variable {Ω : Type} [DecidableEq Ω] [Fintype Ω] (B : Fin 4 → Finset Ω)
    (J : Subgroup (Perm Ω)) (hJ : alternatingGroup Ω ≤ J)

def single (c : Color) : alternatingGroup (Atom B c) →* stabilizer B J :=
  (Perm.ofSubtype.comp (alternatingGroup (Atom B c)).subtype).codRestrict _ (by
    intro a
    change Perm.ofSubtype a.val ∈ stabilizer B J
    refine ⟨hJ (Perm.mem_alternatingGroup.mpr ?_),fun x => ?_⟩
    · rw [Perm.sign_ofSubtype]
      exact Perm.mem_alternatingGroup.mp a.property
    by_cases hx : pattern B x = c.val
    · rw [Perm.ofSubtype_apply_of_mem a.val hx]
      exact (a.val ⟨x,hx⟩).property.trans hx.symm
    · rw [Perm.ofSubtype_apply_of_not_mem a.val hx])

theorem read_single (c : Color) (a : alternatingGroup (Atom B c)) :
    read B J (single B J hJ c a) = (Pi.mulSingle c a.val,1) := by
  apply Prod.ext
  · change (read B J _).1 = Pi.mulSingle c a.val
    funext d
    by_cases hd : d = c
    · subst d
      rw [Pi.mulSingle_eq_same]
      exact Perm.ext fun x => Subtype.ext (Perm.ofSubtype_apply_coe a.val x)
    rw [Pi.mulSingle_eq_of_ne hd]
    apply Perm.ext
    intro x
    exact Subtype.ext (Perm.ofSubtype_apply_of_not_mem a.val
      (show pattern B x.val ≠ c.val from fun h => hd (Subtype.ext (x.property.symm.trans h))))
  · change Perm.sign (Perm.ofSubtype a.val) = 1
    rw [Perm.sign_ofSubtype]
    exact Perm.mem_alternatingGroup.mp a.property

include hJ in
theorem product_mem (f : ∀ c : Color, Perm (Atom B c)) (hf : ∀ c, Perm.sign (f c) = 1) :
    (f,1) ∈ formal B J := by
  change f ∈ (formal B J).comap (MonoidHom.inl _ _)
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro c
  let a : alternatingGroup (Atom B c) := ⟨f c,Perm.mem_alternatingGroup.mpr (hf c)⟩
  exact ⟨single B J hJ c a,read_single B J hJ c a⟩

abbrev Product := ∀ c : Large B, alternatingGroup (Atom B c.val)

def fill (t : Product B) (c : Color) : Perm (Atom B c) :=
  if h : 5 ≤ Fintype.card (Atom B c) then (t ⟨c,h⟩).val else 1

theorem fill_sign (t : Product B) (c : Color) : Perm.sign (fill B t c) = 1 := by
  unfold fill
  split
  · exact Perm.mem_alternatingGroup.mp (t _).property
  exact map_one _

def assemble (t : Product B) : retained B J :=
  ⟨⟨(fill B t,1),product_mem B J hJ _ (fill_sign B t)⟩,(mem_retained B J _).mpr
    ⟨rfl,fun c _ => fill_sign B t c,fun c h => by
      change fill B t c = 1
      rw [fill,dite_eq_right h]⟩⟩

def retainedEquiv : retained B J ≃* Product B where
  toFun g := fun c => ⟨g.val.val.1 c.val,Perm.mem_alternatingGroup.mpr
    (((mem_retained B J _).mp g.property).2.1 _ c.property)⟩
  invFun := assemble B J hJ
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    have hg := (mem_retained B J _).mp g.property
    refine Prod.ext (funext fun c => ?_) hg.1.symm
    dsimp only [assemble,fill]
    split
    · rfl
    · exact (hg.2.2 c ‹_›).symm
  right_inv t := by
    funext c
    apply Subtype.ext
    change fill B t c.val = (t c).val
    rw [fill,dite_eq_left c.property]
  map_mul' _ _ := rfl

theorem retainedEquiv_apply (g : retained B J) (c : Large B) :
    (retainedEquiv B J hJ g c).val = g.val.val.1 c.val := rfl

end GI.Vector.Source.Atoms

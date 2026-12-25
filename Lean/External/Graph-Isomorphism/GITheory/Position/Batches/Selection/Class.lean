module

public import GITheory.Position.Batches.Selection.Flag
public import GITheory.Group.Simple.Diagonal

@[expose] public section

/-!
# Pulling back a conjugacy class from a simple quotient

Any automorphism preserving the simple kernel descends to the quotient.
Consequently an automorphism-invariant conjugacy class of proper,
nontrivial subgroups of the quotient gives a flag in the cover.
-/

namespace GI.Position.Batches.Selection

variable {G T : Type*} [Group G] [Group T]

structure Class (T : Type*) [Group T] where
  U : Subgroup T
  nonzero : U ≠ ⊥
  proper : U ≠ ⊤
  stable : ∀ e : MulAut T, ∃ t : T,
    U.map e.toMonoidHom = U.map (MulAut.conj t).toMonoidHom

namespace Class

variable (C : Class T) (p : G →* T) (hp : Function.Surjective p)

theorem transport (e : MulAut G) (f : MulAut T) (h : ∀ g, f (p g) = p (e g)) :
    (C.U.comap p).map e.toMonoidHom = (C.U.map f.toMonoidHom).comap p := by
  ext g
  rw [Subgroup.mem_map_equiv,Subgroup.mem_comap,Subgroup.mem_comap,Subgroup.mem_map_equiv,
    show f.symm (p g) = p (e.symm g) from f.symm_apply_eq.mpr
      (by rw [h,e.apply_symm_apply])]

include hp

theorem stable_lift [IsSimpleGroup T] (e : MulAut G) (he : p.ker.map e.toMonoidHom = p.ker) :
    ∃ j : G, (C.U.comap p).map e.toMonoidHom =
      (C.U.comap p).map (MulAut.conj j).toMonoidHom := by
  have hk : p.ker ≤ (p.comp e.toMonoidHom).ker := fun x hx =>
    (show e x ∈ p.ker from he ▸ (show e x ∈ p.ker.map e.toMonoidHom from ⟨x,hx,rfl⟩))
  obtain ⟨f,hf⟩ := Simple.descend p hp _ hk
  have hsur : Function.Surjective f := by
    intro t
    obtain ⟨g,rfl⟩ := hp t
    exact ⟨p (e.symm g),by rw [hf,MonoidHom.comp_apply,MulEquiv.coe_toMonoidHom,
      e.apply_symm_apply]⟩
  let a := MulEquiv.ofBijective f ⟨Simple.injective_of_surjective f hsur,hsur⟩
  obtain ⟨t,ht⟩ := C.stable a
  obtain ⟨j,rfl⟩ := hp t
  refine ⟨j,?_⟩
  rw [C.transport p e a hf,ht,C.transport p (MulAut.conj j) (MulAut.conj (p j))
    (by intro g; simp only [MulAut.conj_apply,map_mul,map_inv])]

def pull [IsSimpleGroup T] (hna : ¬ IsMulCommutative T) : Flag G where
  K := p.ker
  V := C.U.comap p
  normal := inferInstance
  simple := (QuotientGroup.quotientKerEquivOfSurjective p hp).isSimpleGroup
  nonabelian := fun ha =>
    hna ((QuotientGroup.quotientKerEquivOfSurjective p hp).isMulCommutative.mp ha)
  above := (Subgroup.comap_lt_comap_of_surjective hp).mpr
    (bot_lt_iff_ne_bot.mpr C.nonzero)
  proper := fun he => C.proper (Subgroup.comap_injective hp (he.trans (Subgroup.comap_top p).symm))
  stable := C.stable_lift p hp

end Class
end GI.Position.Batches.Selection

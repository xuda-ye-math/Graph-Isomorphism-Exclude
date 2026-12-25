module

public import GIReduce.LogSquared.Coordinates.RowGate

@[expose] public section

/-! # A single local observation per large position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


open GI.Vector.Coordinates GI.Vector.Source

def signalOk {X : Type} [DecidableEq X] [Fintype X] (B : Fin 4 → Finset X)
    (J : Subgroup (Equiv.Perm X)) (u : Atoms.stabilizer B J) : Prop :=
  Atoms.toFormal B J u ∈ Atoms.retained B J

private theorem split_iff {H S : Type} [Group H] {π : H →* Equiv.Perm S}
    (D : SlotSplit π) {Ω : D.Big → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)]
    (B : ∀ i, Fin 4 → Finset (Ω i)) (J : ∀ i, Subgroup (Equiv.Perm (Ω i)))
    (q : ∀ i : D.Big, SlotOrbit.Fix π i.val →* Atoms.stabilizer (B i) (J i))
    (g : H) :
    g ∈ D.subgroup B J q ↔ ∀ i : D.Big, ∃ hf : π g i.val = i.val,
      signalOk (B i) (J i) (q i ⟨g,(SlotOrbit.mem_fix π i.val g).mpr hf⟩) := by
  constructor
  · intro hg i
    refine ⟨D.fixed B J q ⟨g,hg⟩ i,?_⟩
    have hk := Atoms.branch_fixed B J D.f (D.p B J q) ⟨g,hg⟩
    exact (Atoms.mem_restrict _ _ _ _).mp hk i
  intro h
  have fix : g ∈ D.f.ker := (D.ker_iff g).mpr fun i => (h i).choose
  refine ⟨⟨g,fix⟩,(Atoms.mem_restrict _ _ _ _).mpr ?_,rfl⟩
  intro i
  exact (h i).choose_spec

namespace Row
variable {C} (R : Row C) (g : R.group)

def passesAt (a : C.activeSlots) (hc : compress C a) (hf : C.activePerm g.val a = a) :=
  signalOk (R.sets a hc) (ambient a hc)
    (R.stationary a hc ⟨g,(SlotOrbit.mem_fix R.perm a g).mpr hf⟩)

def requiresAt (a : C.activeSlots) : Prop :=
  ∀ h : R.large a, ∃ hf : C.activePerm g.val a = a, R.passesAt g a h.choose hf

theorem atom_tests : R.membership g = true ↔ ∀ a, R.requiresAt g a := by
  have h := split_iff R.split R.labels R.J R.q g
  exact (R.membership_iff g).trans (h.trans
    ⟨fun f a ha => f ⟨a,ha⟩,fun f i => f i.val i.property⟩)

theorem fixed_required (a : C.activeSlots) (ha : R.large a)
    (hf : C.activePerm g.val a = a) :
    R.requiresAt g a ↔ R.passesAt g a ha.choose hf :=
  ⟨fun h => (h ha).choose_spec,fun h _ => ⟨hf,h⟩⟩

end Row

end GI.LogSquared.Coordinates.Native
end

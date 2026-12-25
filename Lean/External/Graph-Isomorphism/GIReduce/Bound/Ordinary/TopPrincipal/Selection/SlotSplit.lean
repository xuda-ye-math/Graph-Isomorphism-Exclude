module

public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotOrbit
public import GITheory.Vector.Source.Atoms.Branch

@[expose] public section

/-!
# Splitting large slots from moving small slots

The large-slot permutation has a kernel acting separately on each
large slot. The smaller slots continue moving. A transporter on the
smaller set still belongs to the original coordinate stabilizer.
-/

namespace GI.Vector.Coordinates

open Equiv GI.Vector.Source.Atoms

variable {H S : Type} [Group H] (π : H →* Perm S)

structure SlotSplit where
  large : S → Prop
  [dec : DecidablePred large]
  stable : ∀ g x, large (π g x) ↔ large x

attribute [instance] SlotSplit.dec

namespace SlotSplit

variable {π} (D : SlotSplit π)

abbrev Big := {x : S // D.large x}
abbrev Small := {x : S // ¬ D.large x}

def f : H →* Perm D.Big where
  toFun g := (π g).subtypePerm (D.stable g)
  map_one' := Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one π) x.val)
  map_mul' g h := Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_mul π g h) x.val)

def moving : H →* Perm D.Small where
  toFun g := (π g).subtypePerm (fun x => not_congr (D.stable g x))
  map_one' := Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_one π) x.val)
  map_mul' g h := Perm.ext fun x => Subtype.ext (DFunLike.congr_fun (map_mul π g h) x.val)

theorem f_val (g : H) (x : D.Big) : (D.f g x).val = π g x.val := rfl
theorem moving_val (g : H) (x : D.Small) : (D.moving g x).val = π g x.val := rfl

theorem ker_iff (g : H) : g ∈ D.f.ker ↔ ∀ x : D.Big, π g x.val = x.val := by
  rw [MonoidHom.mem_ker]
  exact ⟨fun h x => congrArg Subtype.val (DFunLike.congr_fun h x),
    fun h => Perm.ext fun x => Subtype.ext (h x)⟩

def atFix (i : D.Big) : D.f.ker →* SlotOrbit.Fix π i.val :=
  Subgroup.inclusion fun g h => (SlotOrbit.mem_fix π _ g).mpr ((D.ker_iff g).mp h i)

def atSmall (x : D.Small) : SlotOrbit.Fix D.moving x →* SlotOrbit.Fix π x.val :=
  Subgroup.inclusion fun g h => (SlotOrbit.mem_fix π _ g).mpr
    (congrArg Subtype.val ((SlotOrbit.mem_fix D.moving x g).mp h))

theorem atSmall_surjective (x : D.Small) : Function.Surjective (D.atSmall x) := by
  intro g
  exact ⟨⟨g.val,(SlotOrbit.mem_fix D.moving _ _).mpr (Subtype.ext
    ((SlotOrbit.mem_fix π _ _).mp g.property))⟩,rfl⟩

variable {Ω : D.Big → Type} [∀ i, DecidableEq (Ω i)] [∀ i, Fintype (Ω i)]
    (B : ∀ i, Fin 4 → Finset (Ω i)) (J : ∀ i, Subgroup (Perm (Ω i)))
    (q : ∀ i : D.Big, SlotOrbit.Fix π i.val →* stabilizer (B i) (J i))

def p (i : D.Big) : D.f.ker →* formal (B i) (J i) :=
  (toFormal (B i) (J i)).comp ((q i).comp (D.atFix i))

theorem p_apply (i : D.Big) (g : D.f.ker) :
    D.p B J q i g = toFormal (B i) (J i) (q i (D.atFix i g)) := rfl

abbrev subgroup : Subgroup H := branch B J D.f (D.p B J q)

theorem fixed (g : D.subgroup B J q) (i : D.Big) : π g.val i.val = i.val :=
  (D.ker_iff _).mp (branch_le _ _ _ _ g.property) i

def factors (hJ : ∀ i, alternatingGroup (Ω i) ≤ J i) :
    D.subgroup B J q →* ∀ i, Product (B i) :=
  branchProduct B J D.f (D.p B J q) hJ

end SlotSplit
end GI.Vector.Coordinates

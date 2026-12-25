module

public import GITheory.Table.Fixed.Coordinates.Copies

@[expose] public section

/-!
# Computing coordinates by sifting

The target of a projection is specified by one quotient element and a
factor index. A lift in the paired permutation group is always defined
and has the requested image. The procedure descends to the section
without choosing a system of quotient representatives.
-/

namespace GI.Tables.Fixed.Copies

open GI.ChiefStep

section

variable {A M : Type} [Group A] [Group M] {n s : ℕ} {T : Subgroup M}
    {q : A →* M} {z : Bundle M T n} (d : Copies q z)
    (ρ : RightAction A (Fin s)) (hf : Function.Injective ρ.toPerm)
    (hq : Function.Surjective q)

def recover (g : A) (i : Fin n) : A :=
  Paired.lift ρ ρ (List.finRange s) (List.finRange s) (d.swapped i) g

variable [IsSimpleGroup T] [Group.IsPerfect T]

include hf hq in
theorem recovered (g : A) (i : Fin n) : q (d.recover ρ g i) = (z.read (q g) i).val :=
  Paired.lift_correct ρ ρ (List.finRange s) (List.finRange s) List.mem_finRange
    List.mem_finRange hf hf _ (d.swapped_generated i) g (hq _)

def readLift (g : A) (i : Fin n) : T :=
  ⟨q (d.recover ρ g i), by rw [d.recovered ρ hf hq]; exact (z.read (q g) i).property⟩

theorem read_lift (g : A) : d.readLift ρ hf hq g = z.read (q g) :=
  funext fun i => Subtype.ext (d.recovered ρ hf hq g i)

end

variable {H : Type} [Group H] {B U : Subgroup H} [B.Normal] {n s : ℕ}
    {T : Subgroup (sectionGroup B U)} {z : Bundle (sectionGroup B U) T n}
    (d : Copies ((QuotientGroup.mk' B).subgroupMap U) z)
    (ρ : RightAction U (Fin s)) (hf : Function.Injective ρ.toPerm)
    [IsSimpleGroup T] [Group.IsPerfect T] [DecidablePred (· ∈ U)] (hu : B ≤ U)

def extend (g : H) : Fin n → T :=
  if h : g ∈ U then d.readLift ρ hf ((QuotientGroup.mk' B).subgroupMap_surjective U) ⟨g,h⟩
  else 1

include hu in
theorem compatible (g h : H) (he : (QuotientGroup.leftRel B) g h) :
    d.extend ρ hf g = d.extend ρ hf h := by
  have hh := hu ((QuotientGroup.leftRel_apply).mp he)
  have ht : g ∈ U ↔ h ∈ U :=
    ⟨fun hg => by simpa using U.mul_mem hg hh,
      fun ha => by simpa using U.mul_mem ha (U.inv_mem hh)⟩
  unfold extend
  by_cases hg : g ∈ U
  · rw [dite_eq_left hg,dite_eq_left (ht.mp hg),d.read_lift,d.read_lift]
    exact congrArg z.read (Subtype.ext (Quotient.sound he))
  · rw [dite_eq_right hg,dite_eq_right (mt ht.mpr hg)]

def readSection (g : sectionGroup B U) : Fin n → T :=
  Quotient.lift (d.extend ρ hf) (d.compatible ρ hf hu) g.val

theorem read_section (g : sectionGroup B U) : d.readSection ρ hf hu g = z.read g := by
  obtain ⟨g,rfl⟩ := (QuotientGroup.mk' B).subgroupMap_surjective U g
  change d.extend ρ hf g.val = _
  rw [extend,dite_eq_left g.property,d.read_lift]

def equivalence : sectionGroup B U ≃* (Fin n → T) :=
  z.computed (d.readSection ρ hf hu) (d.read_section ρ hf hu)

end GI.Tables.Fixed.Copies

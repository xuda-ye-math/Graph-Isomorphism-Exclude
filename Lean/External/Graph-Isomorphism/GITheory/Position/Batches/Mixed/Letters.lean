module

public import GITheory.Position.Batches.Mixed.Split
public import GITheory.Group.Simple.Subnormal

@[expose] public section

/-!
# Perfect alternating subgroups supported on retained letters

On a subset of one letter type, a supported element has trivial base.
Its outer permutation is the identity off the subset and is even there.
Extension by the identity maps the alternating group onto precisely
this supported subgroup. It is perfect as soon as five letters remain.
-/

namespace GI.Position.Batches.Mixed

open Equiv

universe v

variable {G X : Type v} {ι : Type*} [Group G] [Fintype X] [DecidableEq X]
  [DecidableEq ι] {π : Perm X} {B : Finset X}

omit [Fintype X] in
theorem mask_eq_self (h : Stable π B) (hf : ∀ x ∉ B, π x = x) : mask π B h = π := by
  ext x
  by_cases hx : x ∈ B
  · exact mask_in h hx
  · exact (mask_out h hx).trans (hf x hx).symm

omit [Fintype X] in
theorem mask_eq_one (h : Stable π B) (hf : ∀ x ∈ B, π x = x) : mask π B h = 1 := by
  ext x
  by_cases hx : x ∈ B
  · exact (mask_in h hx).trans (hf x hx)
  · exact mask_out h hx

namespace Layout

variable (A : Layout G X ι) {i : ι} (hi : A.letter i) (hb : B ⊆ A.fiber i)

def extend (G : Type v) [Group G] (B : Finset X) : Perm B →* Wreath G X where
  toFun σ := ⟨fun _ => 1,Perm.ofSubtype (p := fun x => x ∈ B) σ⟩
  map_one' := Wreath.ext rfl (map_one _)
  map_mul' _ _ := Wreath.ext (funext fun _ => (one_mul _).symm) (map_mul _ _ _)

include hb in
theorem extend_color (σ : Perm B) (x : X) :
    A.color ((extend G B σ).outer x) = A.color x := by
  by_cases hx : x ∈ B
  · have he : (extend G B σ).outer x = (σ ⟨x,hx⟩).val := Perm.ofSubtype_apply_of_mem _ hx
    rw [he,(A.mem_fiber _ _).mp (hb (σ ⟨x,hx⟩).property),(A.mem_fiber _ _).mp (hb hx)]
  · exact congrArg A.color (Perm.ofSubtype_apply_of_not_mem _ hx)

include hb in
theorem extend_mem (σ : alternatingGroup B) : extend G B σ.val ∈ A.ambient := by
  refine (A.ambient_iff _).mpr ⟨A.extend_color hb σ.val,fun _ => Subgroup.one_mem _,?_⟩
  intro j _
  by_cases hj : j = i
  · subst j
    rw [mask_eq_self (π := (extend G B σ.val).outer) _ (fun x h => Perm.ofSubtype_apply_of_not_mem _ (fun e => h (hb e)))]
    exact (Perm.sign_ofSubtype σ.val).trans (Perm.mem_alternatingGroup.mp σ.property)
  · rw [mask_eq_one _ _,map_one]
    intro x hx
    apply Perm.ofSubtype_apply_of_not_mem
    intro hx'
    exact hj (((A.mem_fiber _ _).mp hx).symm.trans ((A.mem_fiber _ _).mp (hb hx')))

def letterMap : alternatingGroup B →* A.batch B :=
  let f := ((extend G B).comp (alternatingGroup B).subtype).codRestrict A.ambient (A.extend_mem hb)
  f.codRestrict (A.batch B) (fun _ => (within_iff _ _ _).mpr
    (fun _ hx => ⟨Perm.ofSubtype_apply_of_not_mem _ hx,rfl⟩))

include hi hb in
theorem letter_surjective : Function.Surjective (A.letterMap hb) := by
  intro g
  let π := g.val.val.outer
  have hs : Stable π B := moved_mem A.action B g
  have hf := (within_iff A.action B g.val).mp g.property
  have hp : Perm.sign π = 1 := by
    have h := A.letter_sign g.val i hi
    rw [mask_eq_self (π := g.val.val.outer) _ (fun x hx => (hf x (fun e => hx (hb e))).1)] at h
    exact h
  have he : mask π B hs = π := mask_eq_self hs (fun x hx => (hf x hx).1)
  have hσ : π.subtypePerm (p := fun x => x ∈ B) hs ∈ alternatingGroup B := by
    rw [Perm.mem_alternatingGroup,← Perm.sign_ofSubtype]
    exact (congrArg Perm.sign he).trans hp
  refine ⟨⟨_,hσ⟩,Subtype.ext (Subtype.ext (Wreath.ext ?_ he))⟩
  funext x
  by_cases hx : x ∈ B
  · exact (A.no_letter_base g.val (x := x) (by rw [(A.mem_fiber _ _).mp (hb hx)]; exact hi)).symm
  · exact (hf x hx).2.symm

include hi hb in
theorem letter_perfect (h : 5 ≤ B.card) : Group.IsPerfect (A.batch B) := by
  let : Group.IsPerfect (alternatingGroup B) :=
    GI.Alternating.perfect (by rwa [Nat.card_eq_fintype_card,Fintype.card_coe])
  exact perfect_image (A.letterMap hb) (A.letter_surjective hi hb)

end Layout
end GI.Position.Batches.Mixed

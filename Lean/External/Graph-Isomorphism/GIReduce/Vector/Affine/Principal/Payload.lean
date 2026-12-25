module

public import GIReduce.Vector.Affine.Principal.Bundle

@[expose] public section

/-!
# Alternating coordinates on a generated subgroup

The projection can be evaluated on a larger support. Elements of its
kernel on that support may be adjoined without altering any answers.
This allows group data from independent layers to be combined directly.
-/

namespace GI.Vector.Affine

structure Payload (G : Type) [Group G] where
  letters : Bundle
  support : Subgroup G
  read : support →* letters.Product

namespace Payload

open Subgroup

variable {G : Type} [Group G] (A B : Payload G) {U V : Subgroup G}

def invisible := A.read.ker.map A.support.subtype

theorem hidden {g : G} : g ∈ A.invisible ↔ ∃ h : g ∈ A.support, A.read ⟨g,h⟩ = 1 := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  · rintro ⟨h,hg⟩
    exact ⟨⟨_,h⟩,hg,rfl⟩

theorem support_le : A.invisible ≤ A.support := Subgroup.map_subtype_le _

def Realizes (H : Subgroup G) : Prop :=
  ∀ x : A.letters.Product, ∃ g ∈ H, ∃ hg : g ∈ A.support, A.read ⟨g,hg⟩ = x

def sum : Payload G where
  letters := A.letters.sum B.letters
  support := A.support ⊓ B.support
  read := (A.letters.split B.letters).symm.toMonoidHom.comp
    ((A.read.comp (Subgroup.inclusion inf_le_left)).prod
      (B.read.comp (Subgroup.inclusion inf_le_right)))

theorem sum_invisible : (A.sum B).invisible = A.invisible ⊓ B.invisible := by
  ext g
  rw [Payload.hidden,Subgroup.mem_inf,A.hidden,B.hidden]
  constructor
  · rintro ⟨h,hg⟩
    have he : (A.read ⟨g,h.1⟩,B.read ⟨g,h.2⟩) = 1 :=
      (A.letters.split B.letters).symm.injective (hg.trans (map_one _).symm)
    exact ⟨⟨_,congrArg Prod.fst he⟩,⟨_,congrArg Prod.snd he⟩⟩
  · rintro ⟨⟨h₁,e₁⟩,⟨h₂,e₂⟩⟩
    refine ⟨⟨h₁,h₂⟩,?_⟩
    change (A.letters.split B.letters).symm (A.read ⟨g,h₁⟩,B.read ⟨g,h₂⟩) = _
    rw [e₁,e₂]
    exact map_one _

theorem read_mul {g k : G} (hg : g ∈ A.support) (hk : k ∈ A.invisible) :
    A.read ⟨g*k,A.support.mul_mem hg (A.support_le hk)⟩ = A.read ⟨g,hg⟩ := by
  obtain ⟨h,he⟩ := A.hidden.mp hk
  change A.read (⟨g,hg⟩ * ⟨k,h⟩) = _
  rw [map_mul,he,mul_one]

theorem sum_realizes (ha : A.Realizes U) (hb : B.Realizes V)
    (hu : U ≤ B.invisible) (hv : V ≤ A.invisible) : (A.sum B).Realizes (U ⊔ V) := by
  intro x
  obtain ⟨g,hg,hg',he⟩ := ha ((A.letters.split B.letters x).1)
  obtain ⟨k,hk,hk',hf⟩ := hb ((A.letters.split B.letters x).2)
  obtain ⟨hbg,ebg⟩ := B.hidden.mp (hu hg)
  obtain ⟨hak,eak⟩ := A.hidden.mp (hv hk)
  have hx : g ∈ (A.sum B).support := ⟨hg',hbg⟩
  have hy : k ∈ (A.sum B).support := ⟨hak,hk'⟩
  refine ⟨g*k,mul_mem_sup hg hk,(A.sum B).support.mul_mem hx hy,?_⟩
  · change (A.letters.split B.letters).symm
      (A.read (⟨g,hg'⟩ * ⟨k,hak⟩),B.read (⟨g,hbg⟩ * ⟨k,hk'⟩)) = _
    rw [map_mul,map_mul,he,hf,ebg,eak,mul_one,one_mul]
    exact (A.letters.split B.letters).symm_apply_apply _

theorem join_card [Finite G] (ha : A.Realizes U) (hv : V ≤ A.invisible) :
    Nat.card A.letters.Product * Nat.card V ≤ Nat.card (U ⊔ V : Subgroup G) := by
  choose r hr hs he using ha
  let lift (p : A.letters.Product × V) : ↥(U ⊔ V : Subgroup G) :=
    ⟨r p.1 * p.2.val,mul_mem_sup (hr _) p.2.property⟩
  have hi : Function.Injective lift := by
    rintro ⟨x,v⟩ ⟨y,w⟩ h
    have heq : r x * v.val = r y * w.val := congrArg Subtype.val h
    have hx := A.read_mul (hs x) (hv v.property)
    have hy := A.read_mul (hs y) (hv w.property)
    have hxy : x = y := (he _).symm.trans (hx.symm.trans
      ((congrArg A.read (Subtype.ext heq)).trans (hy.trans (he _))))
    subst y
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel heq))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective lift hi

end Payload
end GI.Vector.Affine

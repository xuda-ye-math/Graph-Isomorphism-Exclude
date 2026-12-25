module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Formal
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Scheme
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.LocalPerm

@[expose] public section

/-!
# Reusing the actual slot actions on every numbered label

The stationary subgroup at a label maps into the original slot
stabilizer. Its action on an unsplit position is still the entire
fourth power. The scalar comparison at those positions determines
the full projective product.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra Module Equiv GI.Vector.Affine.Frame GI.Vector.Affine.Frame.Coordinate
open scoped TensorProduct

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

namespace TensorMotion

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

structure LocalSlot (M : TensorMotion F V G) (i : X) (ℓ : ℕ) where
  H : Type
  [group : Group H]
  [finite : Finite H]
  [dec : DecidableEq H]
  read : SlotOrbit.Fix M.π i →* H
  action : Normalized F H (FourthPower.Space F (V i))
  compare : ∀ g, ∃ c : Fˣ, ∀ v, M.fourth.move g.val v i = (c : F) • (action.act (read g)) (v i)
  roster : List H
  full : ∀ a, a ∈ roster
  length : roster.length ≤ 2 ^ ℓ

attribute [instance] LocalSlot.group LocalSlot.finite LocalSlot.dec

theorem LocalSlot.size {M : TensorMotion F V G} {i : X} {ℓ : ℕ} (T : M.LocalSlot i ℓ) :
    Nat.card T.H ≤ 2 ^ ℓ := by
  let := Fintype.ofList T.roster T.full
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective (fun j : Fin T.roster.length => T.roster.get j)
    (fun a => List.mem_iff_get.mp (T.full a))).trans
      ((Fintype.card_fin _).le.trans T.length)

end TensorMotion

namespace Decomposition.Scheme

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {D : Decomposition (N.actionOver F)} (S : D.Scheme)
    (hk : Fintype.card S.family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card S.family.I))

theorem numbered_factor (g : S.stabilizerOver hk i) :
    ∃ c : Fˣ, ∀ v, (S.family.actionOver hk i).ρ.act g v =
      (c : F) • (S.numberedMotion hk i).operator g v := by
  obtain ⟨c,hc⟩ := S.fixed_act _ (S.family.stabilizer S.family.numbering i g)
  exact ⟨c,fun v => (S.family.action_eq hk i g v).trans (hc v)⟩

end Decomposition.Scheme

namespace Join.Quartic

variable {X J : Type}

def active : X ⊕ J → Prop
  | .inl _ => True
  | .inr _ => False

instance decActive : DecidablePred (active (X := X) (J := J))
  | .inl _ => isTrue trivial
  | .inr _ => isFalse id

def index (X J : Type) : Subtype (active (X := X) (J := J)) ≃ X where
  toFun
    | ⟨.inl i,_⟩ => i
    | ⟨.inr _,h⟩ => False.elim h
  invFun i := ⟨.inl i,trivial⟩
  left_inv := by
    rintro ⟨i|j,h⟩
    · rfl
    · exact False.elim h
  right_inv _ := rfl

theorem index_place (x : Subtype (active (X := X) (J := J))) :
    Sum.inl (index X J x) = x.val := by
  rcases x with ⟨i|j,h⟩
  · rfl
  · exact False.elim h

variable {p d ℓ : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Affine.Frame.{0,0} p P d} {F : Type} [Field F] [Algebra N.powerBase.K F]
    {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    {π : N.G →* Perm X}
    (S : Decompose.System (FourthPower.change F N.powerBase.representation) (extend π J) V)
    (L : ∀ j, LineBasis (projectiveFour (line S j).toProjectiveRight))
    [Fintype X] [Fintype J] [DecidableEq X] [DecidableEq J]
    [∀ i, Module.Finite F (V i)] [Nontrivial N.V]
    (hk : Fintype.card (scheme S L).family.I ≤ N.dimension^132)
    (i : Fin (Fintype.card (scheme S L).family.I))

def lines (x : X ⊕ J) (h : ¬active x) : (scheme S L).numberedSlot i x ≃ₗ[F] F := by
  cases x with
  | inl _ => exact (h trivial).elim
  | inr _ => exact LinearEquiv.refl F F

abbrev restricted := π.comp ((scheme S L).stabilizerOver hk i).subtype

theorem full_move (g : (scheme S L).stabilizerOver hk i)
    (v : ∀ x, (scheme S L).numberedSlot i x) (x : X) :
    ((scheme S L).numberedMotion hk i).move g v (.inl x) =
      (moving S).fourth.move g.val (fun k => v (.inl k)) x :=
  (scheme S L).fixed_slot _ ((scheme S L).family.stabilizer
    (scheme S L).family.numbering i g) (.inl x) (v (.inl (π g.val x)))

variable (T : ∀ j, (moving S).LocalSlot j ℓ)

theorem compare_moving (j : X) (g : SlotOrbit.Fix (restricted S L hk i) j) :
    ∃ c : Fˣ, ∀ v, ((scheme S L).numberedMotion hk i).move g.val v (.inl j) =
      (c : F) • (T j).action.act ((T j).read
        (SlotOrbit.up π ((scheme S L).stabilizerOver hk i) j g)) (v (.inl j)) := by
  obtain ⟨c,hc⟩ := (T j).compare (SlotOrbit.up π ((scheme S L).stabilizerOver hk i) j g)
  exact ⟨c,fun v => (full_move S L hk i g.val v j).trans (hc (fun k => v (.inl k)))⟩

def model (xs : List X) (hxs : ∀ x, x ∈ xs) (hnd : xs.Nodup)
    (hsize : 2 ^ Fintype.card X ≤ N.action.weight) :
    ((scheme S L).family.actionOver hk i).LocalModel ℓ := by
  let D := scheme S L
  let s := D.labelGens hk i
  let O := SlotOrbit.scan (restricted S L hk i) s (D.labelGens_top hk i) xs hxs
  let M := D.numberedMotion hk i
  let q := fun j : O.Rep => (T (O.embed j)).read.comp
    (SlotOrbit.up π (D.stabilizerOver hk i) (O.embed j))
  let R := fun j : O.Rep => (T (O.embed j)).action
  letI : DecidablePred (α := (base S).fourth.X) (active (X := X) (J := J)) := decActive
  refine SlotOrbit.Full.localModel (W := D.numberedSlot i) (D.family.actionOver hk i)
    M (D.numbered_factor hk i) O Sum.inl (fun _ _ => rfl) active (index X J) index_place (lines S L i)
    s (D.labelGens_top hk i) (D.tensorBasis i) xs hxs hnd hsize
    (H := fun j => (T (O.embed j)).H) q R
    (fun j => compare_moving S L hk i T (O.embed j))
    (fun j => (T (O.embed j)).roster) (fun j => (T (O.embed j)).full)
    (fun j => (T (O.embed j)).size)

end Join.Quartic
end GI.Vector.Coordinates

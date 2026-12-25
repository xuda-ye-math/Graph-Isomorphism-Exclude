module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Compare
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotSplit

@[expose] public section

/-!
# Marking simple slots and the abelian lines

The homogeneous tensor is indexed by selected slots and a family of
lines. A fixed labeling singles out the large slots. They contribute
only their retained atom actions. This module supplies the indices and
the comparison on all tensor factors outside the moving small subset.
-/

noncomputable section

namespace GI.Vector.Coordinates.SlotSplit

open Equiv GI.Vector.Source.Atoms

variable {F H I S T : Type} [Field F] [Group H] {W : I → Type}
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]
    (M : TensorMotion F W H) {π : H →* Perm S} (A : SlotSplit π) (e : S ⊕ T ≃ I)
    (he : ∀ g x, M.π g (e (.inl x)) = e (.inl (π g x)))

def marked : S ⊕ T → Prop
  | .inl x => ¬ A.large x
  | .inr _ => False

instance markedDec : DecidablePred (A.marked (T := T))
  | .inl x => inferInstanceAs (Decidable (¬ A.large x))
  | .inr _ => isFalse id

abbrev moves (x : I) := A.marked (e.symm x)

def indices : Subtype (A.marked (T := T)) ≃ A.Small where
  toFun
    | ⟨.inl x,h⟩ => ⟨x,h⟩
    | ⟨.inr _,h⟩ => False.elim h
  invFun x := ⟨.inl x.val,x.property⟩
  left_inv := by
    rintro ⟨x|u,h⟩
    · rfl
    · exact False.elim h
  right_inv _ := rfl

def smallEquiv : Subtype (A.moves e) ≃ A.Small :=
  (e.symm.subtypeEquiv (fun _ => Iff.rfl)).trans A.indices

def place (x : A.Small) : I := e (.inl x.val)

theorem smallPlace (x : Subtype (A.moves e)) : A.place e (A.smallEquiv e x) = x.val :=
  congrArg Subtype.val ((A.smallEquiv e).symm_apply_apply x)

include he in
theorem smallAction (g : H) (x : A.Small) :
    M.π g (A.place e x) = A.place e (A.moving g x) :=
  he g x.val

def isLine : S ⊕ T → Prop
  | .inl _ => False
  | .inr _ => True

instance isLineDec : DecidablePred (@isLine S T)
  | .inl _ => isFalse id
  | .inr _ => isTrue trivial

abbrev line (x : I) := isLine (e.symm x)

theorem line_out (x : I) (hl : line e x) : ¬ A.moves e x := by
  unfold moves
  unfold line at hl
  cases h : e.symm x with
  | inl =>
    rw [h] at hl
    exact False.elim hl
  | inr => exact id

include he in
theorem line_stable (g : H) (x : I) (hl : line e x) : line e (M.π g x) := by
  unfold line
  cases h : e.symm (M.π g x) with
  | inr => exact trivial
  | inl y =>
    have hv : M.π g x = e (.inl y) := e.symm_apply_eq.mp h
    have hx := he g ((π g).symm y)
    rw [Equiv.apply_symm_apply,← hv] at hx
    have hm := congrArg e.symm ((M.π g).injective hx)
    unfold line at hl
    rw [Equiv.symm_apply_apply] at hm
    rw [← hm] at hl
    exact hl

def lineAt : ∀ u : S ⊕ T, isLine u → T
  | .inl _,h => False.elim h
  | .inr j,_ => j

theorem lineAt_eq (u : S ⊕ T) (h : isLine u) : Sum.inr (lineAt u h) = u := by
  cases u with
  | inl => exact False.elim h
  | inr => rfl

def lineSpace (b : ∀ j, W (e (.inr j)) ≃ₗ[F] F) (x : I) (hx : line e x) :
    W x ≃ₗ[F] F := by
  have h : e (.inr (lineAt (e.symm x) hx)) = x :=
    (congrArg e (lineAt_eq (e.symm x) hx)).trans (e.apply_symm_apply _)
  exact h ▸ b _

def bigAt : ∀ u : S ⊕ T, ¬A.marked u → ¬isLine u → A.Big
  | .inl x,h,_ => ⟨x,of_not_not h⟩
  | .inr _,_,h => False.elim (h trivial)

private theorem bigAt_eq (u : S ⊕ T) (hu : ¬A.marked u) (hl : ¬isLine u) :
    Sum.inl (A.bigAt u hu hl).val = u := by
  cases u with
  | inl => rfl
  | inr => exact (hl trivial).elim

def bigIndex (x : I) (hx : ¬A.moves e x) (hl : ¬line e x) : A.Big :=
  A.bigAt (e.symm x) hx hl

theorem bigIndex_eq (x : I) (hx : ¬A.moves e x) (hl : ¬line e x) :
    e (.inl (A.bigIndex e x hx hl).val) = x :=
  (congrArg e (A.bigAt_eq (e.symm x) hx hl)).trans (e.apply_symm_apply _)

variable {Ω : A.Big → Type} [∀ j, DecidableEq (Ω j)] [∀ j, Fintype (Ω j)]
    (B : ∀ j, Fin 4 → Finset (Ω j)) (J : ∀ j, Subgroup (Perm (Ω j)))
    (q : ∀ j : A.Big, SlotOrbit.Fix π j.val →* stabilizer (B j) (J j))
    (hJ : ∀ j, alternatingGroup (Ω j) ≤ J j)
    (R : ∀ j, Normalized F (formal (B j) (J j)) (W (e (.inl j.val))))

def observeAt (j : A.Big) : (∀ z, Product (B z)) →* formal (B j) (J j) where
  toFun g := ((retainedEquiv (B j) (J j) (hJ j)).symm (g j)).val
  map_one' := by rw [Pi.one_apply,map_one]; rfl
  map_mul' _ _ := by rw [Pi.mul_apply,map_mul]; rfl

theorem observe_actual (g : A.subgroup B J q) (j : A.Big) :
    A.observeAt B J hJ j (A.factors B J q hJ g) =
      toFormal (B j) (J j) (q j (A.atFix j (branchEquiv B J A.f (A.p B J q) g).val)) := by
  let u := onRetained B J (A.p B J q) j (branchEquiv B J A.f (A.p B J q) g)
  exact congrArg Subtype.val ((retainedEquiv _ _ (hJ j)).symm_apply_apply u)

def onSpace {L : Type} [Group L] {x y : I} (h : x = y)
    (U : Normalized F L (W x)) : Normalized F L (W y) := by
  subst x
  exact U

def pinned (x : I) (hx : ¬A.moves e x) : Normalized F (∀ j, Product (B j)) (W x) :=
  if hl : line e x then Normalized.trivial _ _ _
  else onSpace (A.bigIndex_eq e x hx hl)
    ((R _).comap (A.observeAt B J hJ (A.bigIndex e x hx hl)))

def Fixed : Prop :=
  ∀ j : A.Big, ∀ g : SlotOrbit.Fix π j.val, ∃ c : Fˣ, ∀ v,
    M.move g.val v (e (.inl j.val)) = (c : F) •
      (R j).act (toFormal (B j) (J j) (q j g)) (v (e (.inl j.val)))

private theorem onSpace_factor {L : Type} [Group L] {x y : I} (h : x = y)
    (U : Normalized F L (W x)) (g : H) (l : L) (c : Fˣ)
    (hf : ∀ v, M.move g v x = (c : F) • U.act l (v x)) :
    ∀ v, M.move g v y = (c : F) • (onSpace h U).act l (v y) := by
  subst x
  exact hf

theorem pin_factor (hr : Fixed M A e B J q R) (g : A.subgroup B J q)
    (x : I) (hx : ¬A.moves e x) (hl : ¬line e x) :
    ∃ c : Fˣ, ∀ v, M.move g.val v x =
      (c : F) • (A.pinned e B J hJ R x hx).act (A.factors B J q hJ g) (v x) := by
  let j := A.bigIndex e x hx hl
  let w := A.atFix j (branchEquiv B J A.f (A.p B J q) g).val
  obtain ⟨c,hc⟩ := hr j w
  refine ⟨c,?_⟩
  rw [pinned,dite_eq_right hl]
  apply onSpace_factor
  intro v
  change M.move w.val v _ = (c : F) • (R j).act
    (A.observeAt B J hJ j (A.factors B J q hJ g)) _
  rw [observe_actual]
  exact hc v

end GI.Vector.Coordinates.SlotSplit

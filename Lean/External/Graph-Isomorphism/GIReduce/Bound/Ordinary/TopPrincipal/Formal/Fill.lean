module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Relabel
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Descent

@[expose] public section

/-!
# Adding pinned tensor factors

The action on a moving subset extends to the original family of slots.
Each remaining slot has its own projective representation. The induced
tensor permutation fixes these slots, allowing their internal action
to be read from a product of alternating groups.
-/

noncomputable section

namespace GI.Vector.Coordinates.TensorMotion

open Equiv

variable {F H X : Type} [Field F] [Group H]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]

theorem commute_idle (D : TensorMotion F W H) {g h : H}
    (idle : ∀ x, (D.π g x = x ∧ ∀ v, D.move g v x = v x) ∨
      (D.π h x = x ∧ ∀ v, D.move h v x = v x)) (v : ∀ x, W x) :
    D.move g (D.move h v) = D.move h (D.move g v) := by
  have aux (a b : H) (x : X) (hx : ∀ w, D.move a w x = w x)
      (hy : (D.π a (D.π b x) = D.π b x ∧ ∀ w, D.move a w (D.π b x) = w (D.π b x)) ∨
        (D.π b (D.π b x) = D.π b x ∧ ∀ w, D.move b w (D.π b x) = w (D.π b x))) :
      D.move a (D.move b v) x = D.move b (D.move a v) x := by
    have he : D.move a v (D.π b x) = v (D.π b x) := by
      rcases hy with h' | h'
      · exact h'.2 v
      · rw [(D.π b).injective h'.1,hx]
    rw [hx]
    change _ = D.lift b x (D.move a v (D.π b x))
    rw [he]
    rfl
  funext x
  rcases idle x with ha | hb
  · exact aux g h x ha.2 (idle _)
  exact (aux h g x hb.2 (idle _).symm).symm

variable (p : X → Prop) [DecidablePred p]
    (M : TensorMotion F (fun x : Subtype p => W x.val) H)
    (R : ∀ x, ¬p x → Normalized F H (W x))

def fillPerm : H →* Perm X := Perm.ofSubtype.comp M.π

def changeIn {x y z : X} (he : x = y) (f : W y ≃ₗ[F] W z) :
    W x ≃ₗ[F] W z := by
  subst x
  exact f

private theorem changeIn_apply {x y z : X} (he : x = y) (f : W y ≃ₗ[F] W z)
    (v : ∀ i, W i) : changeIn he f (v x) = f (v y) := by
  subst x
  rfl

def fillLift (g : H) (x : X) : W (fillPerm p M g x) ≃ₗ[F] W x :=
  if hx : p x then
    changeIn (Perm.ofSubtype_apply_of_mem (M.π g) hx) (M.lift g ⟨x,hx⟩)
  else
    changeIn (Perm.ofSubtype_apply_of_not_mem (M.π g) hx) ((R x hx).act g)

theorem on_moving (g : H) (v : ∀ i, W i) (x : X) (hx : p x) :
    fillLift p M R g x (v (fillPerm p M g x)) =
      M.move g (fun y => v y.val) ⟨x,hx⟩ := by
  rw [fillLift,dite_eq_left hx]
  exact changeIn_apply _ _ v

theorem on_pinned (g : H) (v : ∀ i, W i) (x : X) (hx : ¬p x) :
    fillLift p M R g x (v (fillPerm p M g x)) = (R x hx).act g (v x) := by
  rw [fillLift,dite_eq_right hx]
  exact changeIn_apply _ _ v

def fill : TensorMotion F W H where
  π := fillPerm p M
  lift := fillLift p M R
  one x v := by
    by_cases hx : p x
    · rw [on_moving p M R 1 v x hx]
      exact M.one ⟨x,hx⟩ (fun y => v y.val)
    rw [on_pinned p M R 1 v x hx,(R x hx).one]
  mul g h x := by
    by_cases hx : p x
    · obtain ⟨c,hc⟩ := M.mul g h ⟨x,hx⟩
      refine ⟨c,fun v => ?_⟩
      have he := on_moving p M R h (fun y => fillLift p M R g y (v (fillPerm p M g y))) x hx
      rw [on_moving p M R (g*h) v x hx,he]
      have ha : (fun y : Subtype p => fillLift p M R g y.val (v (fillPerm p M g y.val))) =
          M.move g (fun y => v y.val) := funext fun y => on_moving p M R g v y.val y.property
      rw [ha]
      exact hc (fun y => v y.val)
    obtain ⟨c,hc⟩ := (R x hx).act_mul g h
    refine ⟨c,fun v => ?_⟩
    have he := on_pinned p M R h (fun y => fillLift p M R g y (v (fillPerm p M g y))) x hx
    rw [on_pinned p M R (g*h) v x hx,he,on_pinned p M R g v x hx]
    exact hc _

theorem fill_moving (g : H) (v : ∀ i, W i) :
    (fun x : Subtype p => (fill p M R).move g v x.val) =
      M.move g (fun y => v y.val) :=
  funext fun y => on_moving p M R g v y.val y.property

theorem fill_pinned (g : H) (v : ∀ i, W i) (x : X) (hx : ¬p x) :
    (fill p M R).move g v x = (R x hx).act g (v x) := on_pinned p M R g v x hx

theorem fill_commute {g h : H}
    (he : ∀ v, M.move g (M.move h v) = M.move h (M.move g v))
    (hr : ∀ x (hx : ¬p x) v, (R x hx).act g ((R x hx).act h v) =
      (R x hx).act h ((R x hx).act g v)) (v : ∀ x, W x) :
    (fill p M R).move g ((fill p M R).move h v) =
      (fill p M R).move h ((fill p M R).move g v) := by
  funext x
  by_cases hx : p x
  · have ha := fill_moving p M R g ((fill p M R).move h v)
    have hb := fill_moving p M R h ((fill p M R).move g v)
    rw [fill_moving p M R h v,he] at ha
    rw [fill_moving p M R g v] at hb
    exact congrFun (ha.trans hb.symm) ⟨x,hx⟩
  rw [fill_pinned p M R _ _ _ hx,fill_pinned p M R _ _ _ hx,
    fill_pinned p M R _ _ _ hx,fill_pinned p M R _ _ _ hx,hr]

end GI.Vector.Coordinates.TensorMotion

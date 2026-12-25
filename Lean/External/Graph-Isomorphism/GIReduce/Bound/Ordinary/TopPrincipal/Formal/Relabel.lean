module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor

@[expose] public section

/-!
# Saved identifications of equal-type tensor factors

A relabeling uses one linear isomorphism at each slot. Lifts are
conjugated by the identifications at the source and destination.
The scalar law and commutation transfer without choosing bases.
-/

noncomputable section

namespace GI.Vector.Coordinates.TensorMotion

open Equiv

variable {F H X Y : Type} [Field F] [Group H]
    {V : Y → Type} [∀ y, AddCommGroup (V y)] [∀ y, Module F (V y)]
    {W : X → Type} [∀ x, AddCommGroup (W x)] [∀ x, Module F (W x)]
    (M : TensorMotion F V H) (e : X ≃ Y) (E : ∀ x, W x ≃ₗ[F] V (e x))

def changeOut {x : X} {y : Y} (he : e x = y) : W x ≃ₗ[F] V y := by
  subst y
  exact E x

private theorem changeOut_same {x t : X} (he : e x = e t) (v : ∀ i, W i) :
    changeOut e E he (v x) = E t (v t) := by
  have h := e.injective he
  subst x
  rfl

def sectionAt (v : ∀ i, W i) (y : Y) : V y :=
  changeOut e E (e.apply_symm_apply y) (v (e.symm y))

theorem sectionAt_e (v : ∀ i, W i) (x : X) :
    sectionAt e E v (e x) = E x (v x) :=
  changeOut_same e E _ v

def relabelPerm : H →* Perm X :=
  e.symm.permCongrHom.toMonoidHom.comp M.π

def relabelLift (g : H) (x : X) : W (M.relabelPerm e g x) ≃ₗ[F] W x :=
  (changeOut e E (e.apply_symm_apply (M.π g (e x)))).trans
    ((M.lift g (e x)).trans (E x).symm)

theorem sectionAt_move (g : H) (v : ∀ i, W i) :
    sectionAt e E (fun x => M.relabelLift e E g x (v (M.relabelPerm e g x))) =
      M.move g (sectionAt e E v) := by
  funext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [sectionAt_e]
  exact (E x).apply_symm_apply _

def relabel : TensorMotion F W H where
  π := M.relabelPerm e
  lift := M.relabelLift e E
  one x v := by
    apply (E x).injective
    rw [← sectionAt_e e E v,← M.one (e x) (sectionAt e E v)]
    exact LinearEquiv.apply_symm_apply _ _
  mul g h x := by
    obtain ⟨c,hc⟩ := M.mul g h (e x)
    refine ⟨c,fun v => (E x).injective ?_⟩
    rw [map_smul]
    have ha := congrFun (M.sectionAt_move e E (g*h) v) (e x)
    have hb := congrFun (M.sectionAt_move e E h
      (fun z => M.relabelLift e E g z (v (M.relabelPerm e g z)))) (e x)
    rw [sectionAt_e] at ha
    rw [sectionAt_e,M.sectionAt_move] at hb
    rw [ha,hb]
    exact hc (sectionAt e E v)

theorem relabel_move (g : H) (v : ∀ i, W i) :
    sectionAt e E ((M.relabel e E).move g v) = M.move g (sectionAt e E v) :=
  M.sectionAt_move e E g v

theorem relabel_commute {g h : H}
    (he : ∀ v, M.move g (M.move h v) = M.move h (M.move g v)) (v : ∀ i, W i) :
    (M.relabel e E).move g ((M.relabel e E).move h v) =
      (M.relabel e E).move h ((M.relabel e E).move g v) := by
  funext x
  apply (E x).injective
  rw [← sectionAt_e e E,← sectionAt_e e E,M.relabel_move,M.relabel_move,
    M.relabel_move,M.relabel_move,he]

end GI.Vector.Coordinates.TensorMotion

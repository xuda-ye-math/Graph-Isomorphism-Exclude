module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Model
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Words
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.Action.Plain

@[expose] public section

/-!
# A moving slot from the projective image of its stabilizer

The generator list is a Schreier list for the position. Its matrix
image is enumerated by words. Normalization and passage to the fourth
power preserve the comparison on all coordinates.
-/

noncomputable section

namespace GI.Vector.Coordinates.TensorMotion

open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Vector.Affine.Frame

variable {F G X : Type} [Field F] [Group G] {V : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (M : TensorMotion F V G) (i : X)

def align {j : X} (h : j = i) (L : V j ≃ₗ[F] V i) : V i ≃ₗ[F] V i := by
  subst j
  exact L

theorem align_apply {j : X} (h : j = i) (L : V j ≃ₗ[F] V i) (v : ∀ k, V k) :
    align i h L (v i) = L (v j) := by
  subst j
  rfl

theorem align_fourth {j : X} (h : j = i) (L : V j ≃ₗ[F] V i)
    (v : ∀ k, FourthPower.Space F (V k)) :
    Coordinates.fourth F (align i h L) (v i) = Coordinates.fourth F L (v j) := by
  subst j
  rfl

def atSlot (g : SlotOrbit.Fix M.π i) : V i ≃ₗ[F] V i :=
  align i ((SlotOrbit.mem_fix M.π i _).mp g.property) (M.lift g.val i)

theorem atSlot_apply (g : SlotOrbit.Fix M.π i) (v : ∀ k, V k) :
    M.atSlot i g (v i) = M.move g.val v i :=
  align_apply _ _ _ v

theorem atSlot_fourth (g : SlotOrbit.Fix M.π i) (v : ∀ k, FourthPower.Space F (V k)) :
    Coordinates.fourth F (M.atSlot i g) (v i) = M.fourth.move g.val v i :=
  align_fourth _ _ _ v

def slotAction : ProjectiveRight F (SlotOrbit.Fix M.π i) (V i) where
  act := M.atSlot i
  act_mul g h := by
    classical
    obtain ⟨c,hc⟩ := M.move_mul g.val h.val i
    refine ⟨c,fun x => ?_⟩
    let v := Function.update (fun k => (0 : V k)) i x
    have hv : v i = x := Function.update_self ..
    rw [← hv,M.atSlot_apply,M.atSlot_apply,M.atSlot_apply]
    exact hc v

variable [Fintype X] [DecidableEq X] (s : List G) (hs : listGroup s = ⊤)

def slotGens : List (SlotOrbit.Fix M.π i) :=
  asMembers _ (Sift.stabilizerList (RightAction.ofPerm M.π) i s)
    (by rw [Sift.stabilizerList_correct,hs,top_inf_eq])

theorem slotGens_top : listGroup (M.slotGens i s hs) = ⊤ := asMembers_generated _ _ _

theorem slotGens_length : (M.slotGens i s hs).length ≤ Fintype.card X * (2 * s.length) := by
  rw [slotGens,asMembers,List.length_map,List.length_attach]
  exact Sift.stabilizerList_length _ _ _

variable [Finite G] [DecidableEq F] {n ℓ : ℕ}
    (b : Basis (Fin n) F (End F (V i)))
    (hi : Nat.card (ProjectiveImage.image (M.slotAction i)).range ≤ 2 ^ ℓ)

def localSlot : M.LocalSlot i ℓ := by
  let σ := M.slotAction i
  let f := ProjectiveImage.image σ
  let t := M.slotGens i s hs
  let ok := ProjectiveImage.test_eq σ b
  refine
    { H := ProjectiveImage.Local σ
      dec := ProjectiveImage.dec σ b
      read := ProjectiveImage.read σ
      action := (ProjectiveImage.action σ b t (M.slotGens_top i s hs) _ hi).onFourth
      compare := ?_
      roster := WordImage.roster f _ ok t (2 ^ ℓ)
      full := WordImage.full f _ ok t _ (M.slotGens_top i s hs) hi
      length := WordImage.length f _ ok t _ (M.slotGens_top i s hs) hi }
  intro g
  obtain ⟨c,hc⟩ := ProjectiveImage.action_factor σ b t (M.slotGens_top i s hs) _ hi g
  exact ⟨c^4,fun v => (M.atSlot_fourth i g v).symm.trans
    (Normalized.fourth_scale _ _ c hc (v i))⟩

end GI.Vector.Coordinates.TensorMotion

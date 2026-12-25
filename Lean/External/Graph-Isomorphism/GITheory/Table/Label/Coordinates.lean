module

public import GITheory.Table.Label.FactorAction

@[expose] public section

/-!
# The action on a disjoint union of simple factors

Each displayed copy of T is one cluster. The action has the same
kernel as the original automorphism action on the full direct
product. Its local order is bounded by recording the images of a
generating list of one copy.
-/

namespace GI.Tables.Label.Factors

open GI.Simple GI.Tables.Label.Columns

variable {H T : Type} [Group H] [Group T] {a b : ℕ}

theorem hom_equal (f g : T →* T) (l : List T) (hl : listGroup l = ⊤)
    (he : ∀ i, f (l.get i) = g (l.get i)) : f = g := by
  have h : listGroup l ≤ f.eqLocus g := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    obtain ⟨i,rfl⟩ := List.get_of_mem (show x ∈ l from hx)
    exact he i
  rw [hl] at h
  exact MonoidHom.ext (fun x => h (Subgroup.mem_top x))

variable [IsSimpleGroup T] [Group.IsPerfect T] [DecidableEq T]
    (δ : H →* MulAut (Fin a → T)) (t : T) (ht : t ≠ 1) (e : T ≃ Fin b)

def move (g : H) (y : Fin (a * b)) :=
  tag (target δ t (column y) g) (e (entry δ t (column y) g (e.symm (point y))))

omit [IsSimpleGroup T] [Group.IsPerfect T] in
theorem move_tag (i : Fin a) (x : T) (g : H) :
    move δ t e g (tag i (e x)) = tag (target δ t i g) (e (entry δ t i g x)) := by
  rw [move,column_tag,point_tag,e.symm_apply_apply]

def points : RightAction H (Fin (a * b)) where
  act y g := move δ t e g y
  act_one y := by
    obtain ⟨i,x,rfl⟩ := exists_tag y
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [move_tag,entry_one δ t ht,show target δ t i 1 = i from (parents δ t ht).act_one i]
  act_mul y g h := by
    obtain ⟨i,x,rfl⟩ := exists_tag y
    obtain ⟨x,rfl⟩ := e.surjective x
    rw [move_tag,move_tag,move_tag,entry_mul δ t ht,show target δ t i (g * h) =
      target δ t (target δ t i g) h from (parents δ t ht).act_mul i g h]

def layer : Layer (points δ t ht e) (parents δ t ht) where
  parent := column
  covers i := ⟨tag i (e 1),column_tag _ _⟩
  respects _ _ := column_tag _ _

include ht in
theorem same_kernel : (points δ t ht e).toPerm.ker ≤ δ.ker := by
  intro g hg
  have h := ((points δ t ht e).ker_iff_fixed _).mp hg
  have he (i : Fin a) (x : T) :
      target δ t i g = i ∧ entry δ t i g x = x := by
    have hy : move δ t e g (tag i (e x)) = tag i (e x) := h _
    rw [move_tag] at hy
    have hz := finProdFinEquiv.injective hy
    exact ⟨congrArg Prod.fst hz,e.injective (congrArg Prod.snd hz)⟩
  rw [MonoidHom.mem_ker,← inv_inj,inv_one,← map_inv]
  apply MulEquiv.ext
  intro f
  funext i
  have hi := evaluate δ t ht i g f
  rw [(he i (f i)).1,(he i (f i)).2] at hi
  exact hi.symm

include ht in
theorem local_order (i : Fin a) (l : List T) (hl : listGroup l = ⊤) :
    Nat.card ((layer δ t ht e).children i).action.toPerm.range ≤ b ^ l.length := by
  let code := fun g : (parents δ t ht).stabilizer i =>
    fun j : Fin l.length => e (entry δ t i g.val (l.get j))
  have hs : Nat.card (Fin l.length → Fin b) = b ^ l.length := by
    rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  apply le_trans _ hs.le
  apply (layer δ t ht e).order_by i code
  intro g h he y hy
  obtain ⟨j,x,rfl⟩ := exists_tag y
  obtain ⟨x,rfl⟩ := e.surjective x
  change column (tag j (e x)) = i at hy
  rw [column_tag] at hy
  subst j
  have hh := hom_equal (entry δ t i g.val) (entry δ t i h.val) l hl
    (fun j => e.injective (congrFun he j))
  change move δ t e g.val (tag i (e x)) = move δ t e h.val (tag i (e x))
  rw [move_tag,move_tag,hh,show target δ t i g.val = i from g.property,
    show target δ t i h.val = i from h.property]

end GI.Tables.Label.Factors

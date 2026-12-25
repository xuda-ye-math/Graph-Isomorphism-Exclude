module

public import GITheory.Group.Simple.LocalLift
public import GITheory.Group.Primitive.Pairs

@[expose] public section

/-!
# A small suborbit detecting the quotient

For a primitive group not doubly transitive, take a non-diagonal pair
orbit of valency at most half the degree. Its reverse has equal valency.
If no small suborbit detects the quotient, every local lift fixes its
neighbors in both directions. The lifts agree across every edge and
hence globally, contradicting faithfulness.
-/

namespace GI.Primitive

open Equiv Position Simple

variable {X T : Type*} [Group T] (H : Subgroup (Perm X))

abbrev Link (a b x : X) := {y : X // pair H a b x y}

def linkAction (a b x : X) : RightAction ((action H).stabilizer x) (Link H a b x) where
  act y g := ⟨(action H).act y.val g.val, by
    have h := (pair_move g.val⁻¹ a b x y.val).mp y.property
    have hx : g.val⁻¹.val x = x := g.property
    rwa [hx] at h⟩
  act_one y := Subtype.ext ((action H).act_one _)
  act_mul y g h := Subtype.ext ((action H).act_mul _ _ _)

variable {H} [Fintype X]

theorem link_card (hp : (action H).Primitive) (a b x : X) :
    Nat.card (Link H a b x) = valency H a b := by
  classical
  rw [← row_card hp a b x, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

theorem valency_swap (hp : (action H).Primitive) (a b : X) :
    valency H a b = valency H b a := by
  have := hp.nontrivial
  apply Nat.eq_of_mul_eq_mul_left (Fintype.card_pos (α := X))
  rw [← pair_card hp, ← pair_card hp]
  apply count_equiv (Equiv.prodComm X X)
  intro p
  exact ⟨fun ⟨g,hx,hy⟩ => ⟨g,hy,hx⟩,fun ⟨g,hy,hx⟩ => ⟨g,hx,hy⟩⟩

omit [Fintype X] in
theorem fixes_link (a b x y : X) (hxy : pair H a b x y)
    {p : H →* T} (L : Lift (p.comp ((action H).stabilizer x).subtype))
    (hk : L.J ≤ (linkAction H a b x).toPerm.ker) :
    LocalLift.ambient L ≤ (action H).stabilizer y := by
  rintro _ ⟨g,hg,rfl⟩
  exact congrArg Subtype.val (((linkAction H a b x).ker_iff_fixed g).mp (hk hg) ⟨y,hxy⟩)

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem small_neighbor (hp : (action H).Primitive) (hnd : ¬ Double H)
    (p : H →* T) (hs : ∀ x, Function.Surjective (p.comp ((action H).stabilizer x).subtype)) :
    ∃ a b x, 2 * Nat.card (Link H a b x) ≤ Nat.card X ∧
      (linkAction H a b x).toPerm.ker ≤ (p.comp ((action H).stabilizer x).subtype).ker := by
  classical
  obtain ⟨a,b,hab,hle⟩ := small_pair hp hnd
  let L (x : X) := Classical.choice (exists_lift (hs x))
  let J (x : X) := LocalLift.ambient (L x)
  by_contra! hnone
  have hf (u v : X) (huv : 2 * valency H u v ≤ Fintype.card X) (x y : X)
      (he : pair H u v x y) : J x ≤ (action H).stabilizer y := by
    apply fixes_link u v x y he (L x)
    apply (LocalLift.kernel_dichotomy (L x) (linkAction H u v x).toPerm (hs x)).resolve_left
    exact hnone u v x (by rw [link_card hp,Nat.card_eq_fintype_card]; exact huv)
  have he (x y : X) (h : pair H a b x y) : J x = J y := by
    obtain ⟨g,hx,hy⟩ := h
    exact LocalLift.agree (L x) (L y) (hf a b hle x y ⟨g,hx,hy⟩)
      (hf b a ((valency_swap hp a b) ▸ hle) y x ⟨g,hy,hx⟩)
  have hj (x : X) : J x = J a :=
    (pair_constant hp hab (fun y => J y = J a)
      (fun u v h => by rw [he u v h]) a x).mp rfl
  have hk : J a = ⊥ := by
    apply bot_unique
    intro g hg
    apply Subgroup.mem_bot.mpr
    apply Subtype.ext
    ext x
    have hfix : g ∈ (action H).stabilizer x := LocalLift.le (L x) ((hj x).symm.le hg)
    exact (g.val.symm_apply_eq.mp hfix).symm
  have hfull : (J a).map p = ⊤ := LocalLift.onto (L a)
  rw [hk,Subgroup.map_bot] at hfull
  exact bot_ne_top hfull

end GI.Primitive

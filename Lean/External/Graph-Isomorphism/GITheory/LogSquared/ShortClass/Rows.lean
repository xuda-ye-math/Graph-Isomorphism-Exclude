module

public import GITheory.LogSquared.ShortClass.Orbit
public import GITheory.Table.Label.Kernel
public import GITheory.Table.Roster

@[expose] public section

/-!
# Orbit of a single tagged element

The initial table can be large. Only the rows visited from the
selected tag are retained, with the inherited permutation action.
-/

set_option autoImplicit false
namespace GI.LogSquared.ShortClass
open GI.Simple GI.Tables GI.Tables.Label GI.Tables.Label.Columns

variable {G T : Type} [Group G] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    [DecidableEq T] {a b : ℕ} (δ : G →* MulAut (Fin a → T))
    (x : T) (hx : x ≠ 1) (e : T ≃ Fin b) (i : Fin a)
    (s : List G) (hs : listGroup s = ⊤)

def rows := Roster.orbit (Factors.points δ x hx e) s hs (tag i (e x))

theorem size : (rows δ x hx e i s hs).points.length ≤ a*b :=
  (Roster.orbit_size _ _ _ _).trans_eq (Fintype.card_fin _)

theorem size_orbit [Finite T] :
    (rows δ x hx e i s hs).points.length ≤ a * (orbit x).ncard := by
  let p := rows δ x hx e i s hs
  let R := fun y : Fin a × orbit x => tag y.1 (e y.2.val)
  have hm (j : p.Index) : p.atRow j ∈ Set.range R := by
    obtain ⟨g,hg⟩ := (Roster.image_iff (Factors.points δ x hx e) s hs (tag i (e x)) _).mp
      (p.atRow_mem j)
    refine ⟨(Factors.target δ x i g,⟨_,Factors.transport δ x hx i g,rfl⟩),?_⟩
    change Factors.move δ x e g (tag i (e x)) = _ at hg
    rw [Factors.move_tag] at hg
    exact hg
  choose f hf using hm
  have hi : Function.Injective f := by
    intro j k h
    exact p.injective ((hf j).symm.trans ((congrArg R h).trans (hf k)))
  have h := Nat.card_le_card_of_injective f hi
  rw [Roster.Index,Nat.card_fin,Nat.card_prod,Nat.card_fin,Nat.card_coe_set_eq] at h
  exact h

theorem included : δ.ker ≤ (rows δ x hx e i s hs).action.toPerm.ker := by
  let p := rows δ x hx e i s hs
  rw [← Factors.kernel δ x hx e]
  intro g hg
  apply (p.action.ker_iff_fixed g).mpr
  intro j
  apply p.injective
  rw [p.equivariant]
  exact ((Factors.points δ x hx e).ker_iff_fixed g).mp hg _

theorem at_center {g : G} (hg : g ∈ (rows δ x hx e i s hs).action.toPerm.ker) :
    Factors.transport δ x hx i g x = x := by
  let p := rows δ x hx e i s hs
  obtain ⟨j,hj⟩ := List.get_of_mem (show tag i (e x) ∈ p.points from Roster.center _ _ _ _)
  change p.atRow j = _ at hj
  have he := (p.equivariant j g).symm.trans
    (congrArg p.atRow ((p.action.ker_iff_fixed g).mp hg j))
  rw [hj] at he
  change Factors.move δ x e g (tag i (e x)) = _ at he
  rw [Factors.move_tag] at he
  have hh := congrArg point he
  rw [point_tag,point_tag] at hh
  exact e.injective hh

end GI.LogSquared.ShortClass

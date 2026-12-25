module

public import GITheory.Bound.Diagonal.Grouping
public import GITheory.Group.Maps.Actions

@[expose] public section

/-!
# Independent enlargement of the local images

A row projection has a top action and a compatible permutation
action on a partitioned point domain. The enlarged group admits
a separate lift at each row, always with the same top. The lifts
can be chosen independently even if the original images were
correlated.
-/

namespace GI.Faithful.Linked

structure Projection (G Q I X : Type*) [Group G] [Group Q] where
  top : G →* Q
  onto : Function.Surjective top
  rows : Q →* Equiv.Perm I
  points : G →* Equiv.Perm X
  owner : X → I
  moves : ∀ g x, owner (points g x) = rows (top g) (owner x)

namespace Projection

variable {G Q I X : Type*} [Group G] [Group Q] (P : Projection G Q I X)

def original : System G Q I X where
  top := P.top
  rows := RightAction.ofPerm P.rows
  points := RightAction.ofPerm P.points
  fiber i := {x | P.owner x = i}
  moves := by
    rintro g _ x rfl
    have he := P.moves g⁻¹ x
    rw [map_inv,map_inv,map_inv] at he
    exact he

def hull : Subgroup (Q × Equiv.Perm X) where
  carrier := {h | ∀ i, ∃ g, P.top g = h.1 ∧ ∀ x, P.owner x = i → P.points g x = h.2 x}
  one_mem' := by
    intro i
    exact ⟨1,map_one _,fun x _ => by rw [map_one]; rfl⟩
  mul_mem' := by
    intro a b ha hb i
    obtain ⟨g,hg,he⟩ := hb i
    obtain ⟨k,hk,hf⟩ := ha (P.rows b.1 i)
    refine ⟨k*g,by rw [map_mul,hk,hg]; rfl,?_⟩
    intro x hx
    rw [map_mul,Equiv.Perm.mul_apply,hf (P.points g x) (by rw [P.moves,hg,hx]),he _ hx]
    rfl
  inv_mem' := by
    intro a ha i
    obtain ⟨g,hg,he⟩ := ha (P.rows a.1⁻¹ i)
    refine ⟨g⁻¹,by rw [map_inv,hg]; rfl,?_⟩
    intro x hx
    apply a.2.injective
    rw [← he (P.points g⁻¹ x) (by rw [P.moves,map_inv,hg,hx]),
      map_inv]
    exact ((P.points g).apply_symm_apply x).trans (a.2.apply_symm_apply x).symm

def read : P.hull →* Q := (MonoidHom.fst _ _).comp P.hull.subtype

def value : P.hull →* Equiv.Perm X := (MonoidHom.snd _ _).comp P.hull.subtype

theorem ext {g h : P.hull} (hq : P.read g = P.read h) (he : ∀ x, P.value g x = P.value h x) :
    g = h := Subtype.ext (Prod.ext hq (Equiv.Perm.ext he))

def lift : G →* P.hull :=
  (P.top.prod P.points).codRestrict P.hull
    (fun g _ => ⟨g,rfl,fun _ _ => rfl⟩)

theorem read_lift (g : G) : P.read (P.lift g) = P.top g := rfl

theorem value_lift (g : G) : P.value (P.lift g) = P.points g := rfl

theorem read_onto : Function.Surjective P.read := by
  intro q
  obtain ⟨g,rfl⟩ := P.onto q
  exact ⟨P.lift g,rfl⟩

theorem replay (g : P.hull) (i : I) : ∃ h : G, P.top h = P.read g ∧
    ∀ x, P.owner x = i → P.points h x = P.value g x := g.property i

theorem value_moves (g : P.hull) (x : X) :
    P.owner (P.value g x) = P.rows (P.read g) (P.owner x) := by
  obtain ⟨h,ht,he⟩ := P.replay g (P.owner x)
  rw [← he _ rfl,P.moves,ht]

def enlarged : Projection P.hull Q I X :=
  ⟨P.read,P.read_onto,P.rows,P.value,P.owner,P.value_moves⟩

end Projection
end GI.Faithful.Linked

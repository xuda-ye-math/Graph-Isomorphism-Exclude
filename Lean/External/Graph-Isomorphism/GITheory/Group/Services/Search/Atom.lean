module

public import GITheory.Group.Services.Search.Prime

@[expose] public section

/-!
# Extracting a simple subnormal element from a faithful domain

Descend through proper normal pieces. An abelian piece supplies an
element of prime order. In the remaining terminal case the group
itself is minimal normal and hence simple. There are at most n²
strict descents, each of which calls the normal-piece routine once.
-/

namespace GI.Service

open Subgroup

variable {G H X : Type*} [Group G] [Group H]

def SimpleAt (g : G) : Prop :=
  g ≠ 1 ∧ ∃ A : Subgroup G, A.IsSubnormal ∧ IsSimpleGroup A ∧ g ∈ A

abbrev Atom (G : Type*) [Group G] := {g : G // SimpleAt g}

theorem SimpleAt.map {g : G} (hg : SimpleAt g) (f : G →* H)
    (hi : Function.Injective f) (hs : Function.Surjective f) : SimpleAt (f g) := by
  obtain ⟨hn,A,ha,_,hm⟩ := hg
  exact ⟨fun he => hn (hi (he.trans (map_one f).symm)),A.map f,ha.map hs,
    (A.equivMapOfInjective f hi).symm.isSimpleGroup,mem_map_of_mem f hm⟩

theorem SimpleAt.up {K : Subgroup G} {g : K} (hg : SimpleAt g) (hk : K.IsSubnormal) :
    SimpleAt g.val := by
  obtain ⟨hn,A,ha,_,hm⟩ := hg
  exact ⟨fun he => hn (Subtype.ext he),A.map K.subtype,ha.trans' hk,
    (A.equivMapOfInjective K.subtype K.subtype_injective).symm.isSimpleGroup,
    mem_map_of_mem _ hm⟩

def liftAtom {K : Subgroup G} [hK : K.Normal] (a : Atom K) : Atom G :=
  ⟨a.val.val,a.property.up hK.isSubnormal⟩

theorem prime_simple [IsMulCommutative G] {g : G} (hg : (orderOf g).Prime) : SimpleAt g := by
  have : Fact (orderOf g).Prime := ⟨hg⟩
  exact ⟨fun he => hg.ne_one (orderOf_eq_one_iff.mpr he),zpowers g,
    (normal_of_isMulCommutative _).isSubnormal,isSimpleGroup_of_prime_card (Nat.card_zpowers g),
    mem_zpowers g⟩

theorem simple_self [IsSimpleGroup G] {g : G} (hg : g ≠ 1) : SimpleAt g :=
  ⟨hg,⊤,IsSubnormal.top,topEquiv.isSimpleGroup,mem_top _⟩

namespace Domain

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)

def abelianAtom [IsMulCommutative G] : Atom G :=
  let g := nonidentity s (hs ▸ top_ne_bot)
  let a := D.primeOrder g.val g.property
  ⟨a.val,prime_simple a.property⟩

def extract {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G] [Nontrivial G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤) : (k : ℕ) → Nat.card G ≤ 2 ^ k → Atom G
  | 0, hc => by
    have : Finite G := Finite.of_injective _ D.faithful
    exact False.elim ((Finite.one_lt_card (α := G)).not_ge hc)
  | k+1, hc => by
    have : Finite G := Finite.of_injective _ D.faithful
    let A := D.piece s hs
    have : Nontrivial A.sub := A.sub.nontrivial_iff_ne_bot.mpr A.ne
    let t := fullList A.sub A.gens A.generated
    have ht : listGroup t = ⊤ := fullList_eq _ _ _
    if ha : A.abelian then
      have := A.abelian_iff.mp ha
      exact liftAtom ((D.restrict A.sub).abelianAtom t ht)
    else
      match he : D.outside s A.gens with
      | none =>
        have hle := D.outside_none _ _ he
        rw [hs,A.generated] at hle
        have htop := top_unique hle
        have hm := A.kind.resolve_left (mt A.abelian_iff.mpr ha)
        have : IsSimpleGroup G := by
          refine ⟨fun K hk => ?_⟩
          exact (hm.minimal K hk (le_top.trans hle)).imp_right (fun hu => hu.trans htop)
        let g := nonidentity s (hs ▸ top_ne_bot)
        exact ⟨g.val,simple_self g.property⟩
      | some g =>
        have hlt : A.sub < ⊤ := lt_top_iff_ne_top.mpr (by
          intro h
          have hn := (D.outside_some _ _ he).2
          rw [A.generated,h] at hn
          exact hn (mem_top g))
        have hd := subgroup_doubles hlt
        rw [card_top] at hd
        rw [pow_succ'] at hc
        exact liftAtom (extract (D := D.restrict A.sub) (s := t) (hs := ht) k
          (Nat.le_of_mul_le_mul_left (hd.trans hc) (by decide)))

def faithfulAtom : Atom G :=
  D.extract s hs (Fintype.card X ^ 2) (by
    rw [pow_two,← Nat.card_eq_fintype_card]
    exact card_le_degree_pow _ D.faithful)

end Domain
end GI.Service

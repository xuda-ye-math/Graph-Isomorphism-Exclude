module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Translate
public import GIReduce.Table.Fixed.Merge.Aligned
public import GIReduce.Table.Quartic.Listed
public import GITheory.Group.Simple.NormalImages

@[expose] public section

/-!
# Large primitive row images at a smaller degree than the cover

Only the permutation image on the current children must belong to
the bounded class. Its generators and the kernel lifts are computed
in two different permutation representations.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Bound

variable {G H L : Type} [Group G] [Group H] [Group L] {d k s m n : ℕ}
    {R : Numbered k s G} {μ : G →* L} {r : Rates} {t : Tables.Input G}

structure Block (d n : ℕ) (H : Type) [Group H] where
  size : 16 ≤ n
  b : ℕ
  rows : b ≤ n
  action : RightAction H (Fin b)
  primitive : action.Primitive
  bounded : GammaHat d action.toPerm.range
  large : d < b
  order : (imageCap 10).eval (Scales.mk d).P n < Nat.card action.toPerm.range

namespace Block

variable (S : Scope R H) (x : Block d n H)

def projection : Projection k s x.b H x.action.toPerm.range :=
  ⟨S.base,S.length,x.action.toPerm.range.subtype,x.action.toPerm.range.subtype_injective,
    x.action.toPerm.rangeRestrict,x.action.toPerm.rangeRestrict_surjective⟩

def raw : Numbered d x.b x.action.toPerm.range where
  action := x.action.toPerm.range.subtype
  injective := x.action.toPerm.range.subtype_injective
  gens := S.base.gens.map x.action.toPerm.rangeRestrict
  generated := by
    rw [listGroup_map,S.base.generated,
      Subgroup.map_top_of_surjective _ x.action.toPerm.rangeRestrict_surjective]
  classBound := x.bounded

def task : ImageTask d 10 where
  N := n
  min_size := x.size
  b := x.b
  rows := x.rows
  P := x.action.toPerm.range
  gens := Fibers.compress (x.raw S) (x.raw S).gens
  generated := (Fibers.compress_exact _ _).trans (x.raw S).generated
  length := Fibers.compress_length _ _
  classBound := x.bounded
  primitive := x.primitive.range
  large := x.large
  order := x.order

theorem fixed : ((Node.bot (x.task S)).group.comap (x.projection S).project) ≤
    x.action.toPerm.ker := by
  intro g hg
  exact congrArg Subtype.val (Subgroup.mem_bot.mp
    (show x.action.toPerm.rangeRestrict g ∈ (⊥ : Subgroup x.action.toPerm.range) from hg))

end Block

def Rows (J : Subgroup G) (c : Cells G n) : Prop :=
  ∀ i j, Stable J (entries c i j)

abbrev amount (d a N : ℕ) := (GI.Quartic.requestScale d * N) ^ a

structure Service (d : ℕ) (r : Rates) (a b : ℕ) where
  solve {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b) :
    Cmd R r t (Answer H)
  ordinary {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b) :
    OnlyPairs (solve S t hk x c)
  safe {G H L : Type} [Group G] [Group H] [Group L] {k s : ℕ} {R : Numbered k s G}
    (S : Scope R H) (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H)
    (c : Cells H x.b) (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ x.action.toPerm.ker) (hc : Compatible x.action (entries c))
    (hv : Rows (μ.ker.comap S.embed) c) : Safe μ (solve S t hk x c)
  exact {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) (hc : Compatible x.action (entries c)) (hv : Valid f (solve S t hk x c)) :
    Exact ((solve S t hk x c).run f) (Matches x.action (entries c))
  compact {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) : Compact s ((solve S t hk x c).run f)
  cost {G H : Type} [Group G] [Group H] {k s : ℕ} {R : Numbered k s G} (S : Scope R H)
    (t : Tables.Input G) (hk : d ≤ k) (x : Block d (t.measure R) H) (c : Cells H x.b)
    (f : Replies R r t) (hsmall : k ≤ d + s) (hl : S.gens.length ≤ s ^ 2) (hs : SmallCells s c) :
    Query.Within (fun z => z.val.measure R) f (solve S t hk x c)
      ⟨amount d a (t.measure R),amount d a (t.measure R),amount d b (t.measure R)⟩

end GI.Vector.Homogeneous.Terminal.Row

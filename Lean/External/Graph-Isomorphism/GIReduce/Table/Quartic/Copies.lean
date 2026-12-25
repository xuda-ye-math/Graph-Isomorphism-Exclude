module

public import GITheory.Table.Label.Columns
public import GIReduce.Table.Label.Cluster

@[expose] public section

/-!
# Listed local matches without a short wreath call

Give each point an inert tag and keep its parent unchanged. Every fiber
then has at least as many points as tags. The tags preserve the kernel
and do not enlarge a local permutation image.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Tables.Label GI.Tables.Label.Columns

variable {G H : Type} [Group G] [Group H] {d n m u s : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}

structure ListedLayer (p : Layer ρ σ) (d : ℕ) : Prop where
  long : ∀ j, d < (p.children j).points.length
  small : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ (p.children j).points.length

namespace Copies

def points (ρ : RightAction H (Fin n)) (u : ℕ) :=
  copies (fun _ : Fin (u + 1) => MonoidHom.id H) ρ

theorem kernel (ρ : RightAction H (Fin n)) (u : ℕ) :
    (points ρ u).toPerm.ker = ρ.toPerm.ker := by
  ext g
  rw [RightAction.ker_iff_fixed,RightAction.ker_iff_fixed]
  constructor
  · intro h y
    apply tag_injective (0 : Fin (u + 1))
    exact (act _ ρ _ y g).symm.trans (h _)
  intro h y
  obtain ⟨i,x,rfl⟩ := exists_tag y
  exact (act _ ρ _ x g).trans (congrArg (tag i) (h x))

variable (p : Layer ρ σ) (u : ℕ)

def layer : Layer (points ρ u) σ where
  parent y := p.parent (point y)
  covers j := by
    obtain ⟨x,hx⟩ := p.covers j
    exact ⟨tag (0 : Fin (u+1)) x,(congrArg p.parent (point_tag 0 x)).trans hx⟩
  respects y g := by
    obtain ⟨i,x,rfl⟩ := exists_tag y
    rw [points,act,point_tag,point_tag,p.respects]
    rfl

theorem length (j : Fin m) : u + 1 ≤ ((layer p u).children j).points.length := by
  obtain ⟨x,hx⟩ := p.covers j
  rw [Layer.fiber_length]
  apply le_trans (show u + 1 ≤ (Finset.univ : Finset (Fin (u + 1))).card by simp)
  apply Finset.card_le_card_of_injOn (fun i => tag i x)
  · intro i _
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,(congrArg p.parent (point_tag i x)).trans hx⟩
  intro i _ l _ he
  exact (column_tag i x).symm.trans ((congrArg column he).trans (column_tag l x))

theorem order (j : Fin m) : Nat.card ((layer p u).children j).action.toPerm.range ≤
    Nat.card (p.children j).action.toPerm.range := by
  apply (layer p u).order_by j (p.children j).action.toPerm.rangeRestrict
  intro g h he y hy
  obtain ⟨i,x,rfl⟩ := exists_tag y
  change p.parent (point (tag i x)) = j at hy
  rw [point_tag] at hy
  rw [points,act,act]
  exact congrArg (tag i) ((p.same_local j _ _).mp (congrArg Subtype.val he) x hy)

theorem listed (hd : d ≤ u) (h : ∀ j, Nat.card (p.children j).action.toPerm.range ≤ 2 ^ u) :
    ListedLayer (layer p u) d where
  long j := (Nat.succ_le_succ hd).trans (length p u j)
  small j := ((order p u j).trans (h j)).trans
    (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans (length p u j)))

end Copies

theorem local_listed {R : Numbered d s G} (S : Scope R H) (r : Rates)
    (t : Tables.Input G) (hd : 1 ≤ d) {M K : Subgroup H} (p : Point M K)
    (hl : ListedLayer p.layer d) (c : Cells H p.size) (a : Fin p.clusters) (g : H) :
    p.localMatch S r t hd c a g =
      .charge (p.scanUnits S a * t.measure R ^ r.operation)
        (S.listed r t hd p.layer a c g (p.lifts S a)) := by
  have ho := hl.small a
  rw [Point.localMatch,dite_eq_right (hl.long a).not_ge,p.order_exact,ite_eq_left ho]

end GI.Tables.Fixed.Quartic

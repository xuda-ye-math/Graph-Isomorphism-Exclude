module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Upper.Solver
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Lower
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Abelian.Price

@[expose] public section

/-!
# Primitive row solver over a separate covering group

A trivial radical goes straight to the listed-label algorithm.
Otherwise the lifted radical interval supplies the abelian steps.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic

variable {G H L : Type} [Group G] [Group H] [Group L] {d k l s n v : ℕ}
    {x : ImageTask d l} {R : Numbered k s G}
    (D : Projection k s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (hk : d ≤ k) (z : Radical.Done x (Fixed.Quartic.exponent d))
    (path : Interval x z.base)

def chain : At D R r t (Node.bot x) :=
  match path with
  | .empty h => fun τ hb c =>
    upper D S r t hd hk z τ ((Subgroup.comap_mono h).trans hb) c
  | .nonempty T => lower D S t (by omega) T z.solvable (upper D S r t hd hk z)

variable (f : Replies R r t)

theorem chain_sound : Fixed.Sound t f (chain D S r t hd hk z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_sound D S r t hd hk z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_sound D S t (by omega) T z.solvable _ f (upper_sound D S r t hd hk z f)

theorem chain_compact : Compressed t f (chain D S r t hd hk z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_compact D S r t hd hk z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_compact D S t (by omega) T z.solvable _ f (upper_compact D S r t hd hk z f)

theorem chain_ordinary : OnlyPairs.forRows (chain D S r t hd hk z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_ordinary D S r t hd hk z τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_ordinary D S t (by omega) T z.solvable _ (upper_ordinary D S r t hd hk z)

theorem chain_safe (μ : G →* L) (hi : μ.ker ≤ S.embed.range)
    (hf : μ.ker.comap S.embed ≤ D.project.ker) :
    SafeSolver μ S (chain D S r t hd hk z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_safe D S r t hd hk z μ hi hf τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact Safe.lower D S t (by omega) T z.solvable _ μ hi hf
      (fun f => upper_sound D S r t hd hk z f) (upper_safe D S r t hd hk z μ hi hf)

theorem chain_within (hN : t.measure R ≤ v) (ho : t.measure R ^ r.operation ≤ v)
    (hs : Nat.card z.base.group ≤ t.measure R ^ 4) (hb : x.b ≤ t.measure R)
    (hu : Metered t f v 0 1 (upper D S r t hd hk z)) (ρ : RightAction H (Fin n))
    (hf : (Node.bot x).group.comap D.project ≤ ρ.toPerm.ker) (c : Cells H n)
    (hp : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (chain D S r t hd hk z path ρ hf c)
      ⟨v ^ 61,v ^ 61,v ^ 13⟩ := by
  cases path with
  | empty h =>
    have hv : 2 ≤ v := (by decide : 2 ≤ 16).trans ((t.min_measure R).trans hN)
    have hw : charge v n 0 1 ≤ v ^ 61 := by
      rw [charge,Nat.one_mul]
      exact Size.up hv (Size.mul (Abelian.square (R := R) (r := r) (t := t) ⟨hN,ho⟩ hn) (le_refl (v ^ 34))) (by decide)
    exact Charges.raise (hu ρ ((Subgroup.comap_mono h).trans hf) c hp hn hc) hw hw le_rfl
  | nonempty T =>
    exact lower_within D S t (by omega) T z.solvable _ f hN ho hs hb hu ρ hf c hp hn hc

end GI.Vector.Homogeneous.Terminal.Row

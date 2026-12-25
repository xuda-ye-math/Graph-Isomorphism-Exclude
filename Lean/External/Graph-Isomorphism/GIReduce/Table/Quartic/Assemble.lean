module

public import GIReduce.Table.Quartic.Lower
public import GIReduce.Table.Quartic.Prepare
public import GIReduce.Table.Quartic.Upper

@[expose] public section

/-!
# Combining the solvable interval with the listed solver

An empty interval passes the row action directly to the quotient solver.
A strict interval lifts the abelian steps through the original projection.
-/

namespace GI.Tables.Fixed.Quartic

open GI.Faithful GI.Tables.Fixed.Cost

variable {G H : Type} [Group G] [Group H] {d s k n : ℕ}
    {x : ImageTask d k} {R : Numbered d s G}
    (D : Projection d s x.b H x.P) (S : Scope R H) (r : Rates) (t : Tables.Input G)
    (hd : 5 ≤ d) (z : Radical.Done x (exponent d)) (path : Interval x z.base)

def assemble : Prefix.At D R (Prefix.rates r (exponent d)) t (Node.bot x) :=
  match path with
  | .empty h => fun τ hb c =>
    upper D S r t hd z τ ((Subgroup.comap_mono h).trans hb) c
  | .nonempty T => lower D S t (by omega) T z.solvable (upper D S r t hd z)

variable (f : Replies R (Prefix.rates r (exponent d)) t)

theorem assemble_sound : Sound t f (assemble D S r t hd z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_sound D S r t hd z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_sound D S t (by omega) T z.solvable _ f (upper_sound D S r t hd z f)

theorem assemble_compact : Compressed t f (assemble D S r t hd z path) := by
  cases path with
  | empty h =>
    intro m τ hb c
    exact upper_compact D S r t hd z f τ ((Subgroup.comap_mono h).trans hb) c
  | nonempty T =>
    exact lower_compact D S t (by omega) T z.solvable _ f (upper_compact D S r t hd z f)

theorem assemble_price (hN : x.N ≤ t.measure R) (hg : S.gens.length ≤ t.measure R ^ 3)
    (hh : x.b ^ 14 ≤ t.measure R ^ 4) (ρ : RightAction H (Fin n))
    (hk : (Node.bot x).group.comap D.project ≤ ρ.toPerm.ker)
    (c : Cells H n) (hpos : 1 ≤ n) (hn : n ≤ t.measure R ^ 4) (hc : SmallCells s c) :
    Query.Within (fun q => q.val.measure R) f (assemble D S r t hd z path ρ hk c)
      (bill R (Prefix.rates r (exponent d)) t (L R (Prefix.rates r (exponent d)) t ^ 61)) := by
  have hu : Metered t f 0 1 (upper D S r t hd z) := upper_metered D S r t hd z f hN hg
  cases path with
  | empty h =>
    let r' := Prefix.rates r (exponent d)
    have h₂ : 2 ≤ L R r' t := PrimitiveCost.two R t r' 0
    have hs := Nat.pow_le_pow_left (Cost.rows R r' t hn) 2
    rw [← Nat.pow_mul] at hs
    have hw : charge (L R r' t) n 0 1 ≤ L R r' t ^ 61 := by
      rw [charge,Nat.one_mul]
      exact Size.up h₂ (Size.mul hs (le_refl (L R r' t ^ 34))) (by decide)
    exact Charges.raise (hu ρ ((Subgroup.comap_mono h).trans hk) c hpos hn hc) hw hw le_rfl
  | nonempty T =>
    exact lower_within D S t (by omega) T z.solvable _ f (z.toState.small_uniform.trans hh)
      (x.rows.trans hN) hu ρ hk c hpos hn hc

end GI.Tables.Fixed.Quartic

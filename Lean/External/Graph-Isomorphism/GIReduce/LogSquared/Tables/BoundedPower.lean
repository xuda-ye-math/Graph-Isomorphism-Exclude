module

public import GIReduce.LogSquared.Tables.Large

@[expose] public section

/-!
# The table theorem for a polynomial-order factor or a narrow action

For any fixed leaf exponent, no refinement input remains in this range.
The width exponent and the outer exponent are chosen once, independently
of the action, the row count and the degree parameter.
-/

set_option autoImplicit false
namespace GI.LogSquared.Star
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Vector.Homogeneous.Terminal

variable {G L X Y : Type} [Group G] [Group L] {n : ℕ}
    {ρ : RightAction G (Fin n)}

namespace Flags
variable {k j : ℕ} {τ : RightAction G (Fin k)}

namespace Parts
variable (F : Parts τ) (ρ : RightAction G (Fin n))

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

variable {μ : G →* L} {s d b w a e : ℕ} (R : Numbered b s G)
    {I : Interface d} (hg : Port I ((d+2)^e) μ) (main : CFSG) (h : F.Copies ρ T) (ha : ¬ Simple.NaturalAlternating T)
    (hf : μ.ker ≤ τ.toPerm.ker) (hr : μ.ker ≤ ρ.toPerm.ker)

variable (rels : List G) (hrels : listGroup rels = μ.ker)
    (hn : 0 < n) (ht : (ρ.comap (F.part Finset.univ).subtype).Transitive)
    (hw : CFSG.Scale.outerPower+1 ≤ w)
    (he : max GI.LogSquared.Models.orderPower 16 ≤ e) (hp : 1 ≤ a)
    (c : Cells G n) (f : Reply I)

theorem degree_power (d : ℕ) {e r : ℕ} (h : r ≤ e) : d^r ≤ (d+2)^e :=
  (Nat.pow_le_pow_left (Nat.le_add_right d 2) _).trans (Nat.pow_le_pow_right (by omega) h)

theorem leaf_power (n : ℕ) (hp : 1 ≤ a) : n ≤ (n+2)^a :=
  (Nat.le_add_right n 2).trans ((pow_one _).ge.trans (Nat.pow_le_pow_right (by omega) hp))

def runPower (more : F.Remaining ρ R ((d+2)^e) ((n+2)^a)) : Solver I (Answer G) :=
  let hpos := Nat.one_le_pow e (d+2) (Nat.succ_pos _)
  let u := F.makeTrees ρ R hg.classBound main hf hr hpos
    (degree_power d ((le_max_left _ _).trans he))
    (F.genuine ρ h ha) more
  F.matchPower ρ R hg rels hrels main h ha hn ht hf hr hpos (leaf_power n hp) hw u c

theorem runPower_rate (more : F.Remaining ρ R ((d+2)^e) ((n+2)^a))
    (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let x := F.runPower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c more
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) := by
  let hpos := Nat.one_le_pow e (d+2) (Nat.succ_pos _)
  let u := F.makeTrees ρ R hg.classBound main hf hr hpos
    (degree_power d ((le_max_left _ _).trans he))
    (F.genuine ρ h ha) more
  exact F.power_rate ρ R hg rels hrels main h ha hn ht hf hr hpos (leaf_power n hp) hw u c f
    le_rfl le_rfl hx hs

theorem bounded_rate (small : n ≤ (d+2)^e ∨ Nat.card T ≤ (n+2)^a)
    (hx : Rectangle (entries c)) (hs : Row.Rows μ.ker c) :
    let hpos := Nat.one_le_pow e (d+2) (Nat.succ_pos _)
    let x := F.runPower ρ R hg main h ha hf hr rels hrels hn ht hw he hp c
      (F.bounded ρ R h ha hpos small)
    Budget ((d+2)^e) s ((n+2)^(routePower a w)) f x ∧ Compact s (x.run f) ∧
      (Valid f x → Exact (x.run f) (Matches ρ (entries c))) :=
  F.runPower_rate ρ R hg main h ha hf hr rels hrels hn ht hw he hp c f
    (F.bounded ρ R h ha (Nat.one_le_pow e (d+2) (Nat.succ_pos _)) small) hx hs

end Parts
end Flags
end GI.LogSquared.Star

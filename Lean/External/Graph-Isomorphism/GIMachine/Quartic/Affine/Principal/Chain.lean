module

public import GIMachine.Quartic.Affine.Principal.Restriction

@[expose] public section

/-!
# Iterating restrictions with a fixed ambient frame

A restriction is a cursor into the chain. A packed level is stationary,
so padding with the remaining dimension budget reproduces the exact
last frame of the recursive construction. The final packing is obtained
by one more assembly at that frame.
-/

namespace GI.RAM.First.Quartic.Inflation.Affine.Principal

open Formula Image GI.Faithful GI.Vector.Affine

namespace Chain

open GI.Vector.Affine.Frame

variable {p d a : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0,0} p P d}
    (h : GI.Simple.ExceptionalAut.{0} d a) (R : ℕ) (r : M.Restriction)

def stage := (assemble r.simple r.positive h R).result

def update (r : M.Restriction) : M.Restriction :=
  match stage h R r with
  | .restrict s => r.comp s.toRestriction
  | .packed _ => r

def Terminated (z : M.Chain a R) (r : M.Restriction) : Prop :=
  ∃ b : r.child.Packing r.child.initial a R,
    stage h R r = .packed b ∧ z = ⟨r,b⟩

theorem build_eq (k : ℕ) (hw : r.child.action.weight ≤ k) :
    let z := (build h R k r.child r.simple r.positive hw).result
    Terminated h R ⟨r.comp z.last,z.packed⟩ ((update h R)^[k] r) := by
  induction k generalizing r with
  | zero =>
    exact False.elim ((r.child.action.weight_pos
      (r.child.commutant_field r.simple r.positive)).not_ge hw)
  | succ k ih =>
    rw [build]
    dsimp only
    split
    · next b hb =>
      have hs : stage h R r = .packed b := hb
      have hu : update h R r = r := by rw [update,hs]
      rw [Function.iterate_fixed hu]
      exact ⟨b,hs,rfl⟩
    · next s hs =>
      have he : stage h R r = .restrict s := hs
      have hu : update h R r = r.comp s.toRestriction := by rw [update,he]
      rw [Function.iterate_succ_apply,hu]
      exact ih (r.comp s.toRestriction)
        (Nat.le_of_lt_succ ((s.weight_lt s.strict).trans_le hw))

variable (hs : M.action.Simple) (hn : 0 < M.dimension)

def last := (update h R)^[M.dimension] (Restriction.refl M hs hn)

theorem chain_eq :
    Terminated h R (M.chain h R hs hn).result (last h R hs hn) :=
  build_eq h R (Restriction.refl M hs hn) M.dimension
    (by change M.action.weight ≤ M.dimension; rw [M.dimension_eq]; exact M.action.weight_le)

end Chain
end GI.RAM.First.Quartic.Inflation.Affine.Principal

module

public import GITheory.Group.Height.Outer.Geck.Collect.Parabolic
public import GITheory.Group.Height.Outer.Geck.Bruhat.SplitHeight
public import GITheory.Group.Height.Outer.Geck.Weyl.Center
public import GITheory.Group.Height.Outer.Catalog

@[expose] public section

/-!
# Central quotients of split groups over large fields

Above five elements the torus separates all positive roots. Its
fixed-point set in the positive group is trivial, so the adjoint
matrix group has trivial center. The local height estimate for
the matrix group therefore applies to every central image.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type} [Field K] [Finite K]

theorem center_eq_bot (s : Coloring b) (hq : 4 ≤ Nat.card K) :
    Subgroup.center (group b K) = ⊥ :=
  split_center s (split_bruhat b K) (split_disjoint b K)
    ((splitCoordinates s K).centralizer_of_squares
      (fun i => split_squares s K i.val) (fun _ => hq))

theorem split_large {T : Type} [Group T] [Finite T] (s : Coloring b)
    (hi : Nat.card ι ≤ 240) (hq : 5 < Nat.card K)
    (p : group b K →* T) (hp : Function.Surjective p)
    (hk : p.ker ≤ Subgroup.center (group b K)) : Low T := by
  let _ := split_group_finite b K
  have ht : p.ker = ⊥ := le_bot_iff.mp (hk.trans (center_eq_bot s (by omega)).le)
  let e := MulEquiv.ofBijective p ⟨(MonoidHom.ker_eq_bot_iff p).mp ht,hp⟩
  exact (split_low_of_coordinates s K (split_support b K) (splitCoordinates s K) hi hq).transport e

end GI.Geck.Bruhat

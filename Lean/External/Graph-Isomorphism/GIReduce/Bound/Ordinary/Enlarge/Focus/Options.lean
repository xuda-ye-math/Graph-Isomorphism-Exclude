module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Dispatch

@[expose] public section

/-!
# Budgets for retaining a small top in the two-row construction
-/

namespace GI.Faithful.Linked.Paired

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (x : Paired d m s k n G Q)

open GI.Bound GI.Faithful.Ordinary

variable {j : Internal d} {F : Frame j} {c : Rules} {r : Tables.Rates} {p : Monomial}

structure FocusOptions (F : Frame j) (c : Rules) (r : Tables.Rates) (p : Monomial) (a : ℕ) : Prop where
  support : Matching.Support c r p j
  more : Matching.Support c r (Input.cube p) j
  further : Matching.Support c r (Input.cube (Input.cube p)) j
  localMore : Input.Focus.Support F c r (Input.cube p) a
  localFurther : Input.Focus.Support F c r (Input.cube (Input.cube p)) a
  width : x.width ≤ p.eval (Scales.mk d).P j.measure
  classBound : GammaHat d G
  rows : ∀ i, Nat.card (x.B.fiber i) ≤ a
  small : F.topLog = 0 → Nat.clog 2 (Nat.card Q) ≤ (d+2+Nat.clog 2 j.measure)^c.index
  room : Nat.clog 2 (Nat.card Q) + a * Nat.clog 2 (n*n) + a * Nat.clog 2 (n*n) ≤
    F.scale * c.ambient.eval (Scales.mk d).P (Nat.clog 2 j.measure+1)

variable (H : x.FocusOptions F c r p a)

include H in
theorem focusBoundedSide (e : Fin 2) : GammaHat d (x.B.side e).toPerm.range :=
  GammaHat.of_surjective _ (MonoidHom.rangeRestrict_surjective _) H.classBound

end GI.Faithful.Linked.Paired

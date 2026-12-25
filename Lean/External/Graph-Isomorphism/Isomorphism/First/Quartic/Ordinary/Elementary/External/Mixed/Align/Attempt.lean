module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Align.Normalized

@[expose] public section

/-!
# The alignment witness and its projection to a batch element
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut

open Formula Image GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Prime
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cover


private theorem strip_pair {X Y : Type} (l : List X) (q : X → Option Y) :
    (l.findSome? (fun g => (q g).map (Prod.mk g))).map Prod.fst =
      l.find? (fun g => (q g).isSome) := by
  induction l with
  | nil => rfl
  | cons g t ih =>
    rw [List.findSome?_cons,List.find?_cons]
    cases q g
    · exact ih
    · rfl

namespace Batch

variable (b : Batch) (j : b.x.I) (g : b.x.N.A.ambient)

abbrev attempt (m : b.M) := Span.adjust b.x b.rs (b.ts j) (m.val*g)
abbrev admitted (m : b.M) := (b.attempt j g m).isSome
abbrev align := b.x.N.D.firstAlignment b.x.B.e b.x.N.a b.x.b b.rs (b.ts j) b.ys g

theorem locate : (b.align j g).map Prod.fst = b.ys.find? (b.admitted j g) :=
  strip_pair b.ys (b.attempt j g)

theorem absent : b.ys.find? (b.admitted j g) = none ↔ b.align j g = none := by
  rw [← b.locate,Option.map_eq_none_iff]

theorem succeeds (m : b.M) (v : b.x.N.Cˣ) (e : b.align j g = some (m,v)) :
    b.ys.find? (b.admitted j g) = some m ∧ b.attempt j g m = some v := by
  refine ⟨by rw [← b.locate,e]; rfl,?_⟩
  change b.ys.findSome? (fun l => (b.attempt j g l).map (Prod.mk l)) = some (m,v) at e
  obtain ⟨_,_,_,_,w,_⟩ := List.findSome?_eq_some_iff.mp e
  obtain ⟨v',p,h⟩ := Option.map_eq_some_iff.mp w
  cases h
  exact p

end Batch

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Cut


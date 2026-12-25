module

public import GIReduce.Algebra.Finite.Cost.Assembly.Terminal

@[expose] public section

/-!
# Charging the assembly of unshortened recursive answers

In a split we may translate two successful answers, the first
before entering the residual and the second at the return. The
flags supplied by the schedule determine the actual translations.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Assembly

open PermutationProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]
    {N : Frame.{u,v} p P} {c : Capacity P} {h : ℕ} (e : Fits c N h)

def limit (p d b g : ℕ) :=
  branchUnits d b (branchCap b) +
    ((2+d*d*compressionRate d b) + maxSize p d b g*compressionRate d b)

def gather (s ws : List N.G) (hw : ws.length ≤ branchCap c.b)
    (kids : N.G → Option (GeneratorCoset (listGroup s))) (hk : ∀ w, SmallAnswer P (kids w)) :
    Fee (limit p (Fintype.card P) c.b c.g) :=
  plus ⟨_,(together_spec (listGroup s) N.points ws kids N.π N.faithful N.full e.points hw hk).bound⟩
    (free _)

def cut (before : Bool) (a : Option (GeneratorCoset N.G)) (ha : SmallAnswer P a) :
    Fee (limit p (Fintype.card P) c.b c.g) :=
  let moves : Fee 2 := ⟨before.toNat + a.isSome.toNat,by cases before <;> cases a <;> simp⟩
  plus (free _) (plus
    (plus moves ⟨_,(finish_spec N.π N.faithful N.points N.full e.points a (of_small ha)).bound⟩)
    (free _))

def terminal {S : Set N.G} {extra budget : ℕ} (r : Result S extra budget)
    (ha : Sized (maxSize p (Fintype.card P) c.b c.g) r.answer) :
    Fee (limit p (Fintype.card P) c.b c.g) :=
  plus (free _) (plus (free _)
    ⟨_,(shorten_spec N.π N.faithful N.points N.full e.points r ha).bound⟩)

def rates (p : ℕ) [Fact p.Prime] (c : Capacity P) : Rates.{u,v} p c where
  phase := 0
  body := limit p (Fintype.card P) c.b c.g
  start _ := free _
  main _ _ := free _
  simple _ _ := free _
  narrow _ _ _ := free _
  affine e x hs := terminal e (x.scalar hs) (affine_size e hs x)
  subspace e x _ hs := terminal e (x.scalar (a := 0) hs)
    ((rows_size e hs x).weaken (Nat.le_add_right _ _))
  cut e _ _ b a ha := cut e b a ha
  gather e s ws hw kids hk := gather e s ws hw kids hk

end GI.FiniteAlgebra.Dispatch.Cost.Assembly

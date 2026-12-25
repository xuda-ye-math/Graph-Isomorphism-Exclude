module

public import Isomorphism.First.Caller.Direct.Joint
public import Isomorphism.First.Caller.Primitive.Growth
public import GIMachine.First.Restrict.Compress

@[expose] public section

/-!
# A single labelled joint action on the first nonabelian factor

The lower and upper lists are already paired with row permutations.
The result is the uncompressed numerical coset with its degree in front.
Its length will be bounded using the local run itself.
-/

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Faithful (Numbered)

variable {G : Type} [Group G] {d p a : ℕ}
    {R : Numbered d p G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (aut : Simple.ExceptionalAut.{0} d a)
    (x : Tables.Residual R t 10) (F : Fixed.First (Fixed.task x).image)
    (ha : ¬ IsMulCommutative F.U)

def rawAnswer (z : Answer x.acting) :=
  Window.Compact.packet (z.map (GeneratorCoset.project x.scope.base.action))

def compacted : Fixed.Cmd R (localRates r a) t (Answer x.acting) :=
  (body r hd aut x F ha).bind fun z => .done (shrink x.scope.base z)

theorem direct_eq :
    direct (Fixed.Prefix.merge r hd aut) x F a ha =
      Fixed.Power.resize R (localRates r a) t 13 (Fixed.Power.here R t 13)
        (compacted r hd aut x F ha) := by
  rw [compacted,← one_eq]
  rfl

structure JointBlock (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (f : w.FirstReplies h hf (localRates r a)),
    (∀ q : w.FirstTask h hf (localRates r a), q.val.Good w.p (f q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : ¬ IsMulCommutative F.U,
      let D := body r hd (aut d hd) x F ha
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse →
        LocalRun (Resolve.rawPort k w h hf f) code
          (s.set 0 (factorOutput (Fixed.task x) F x.restricted))
          (s.set 0 (rawAnswer x (D.run f))) (D.requests f)
          (A * (work w h hf f x D)^b)

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian

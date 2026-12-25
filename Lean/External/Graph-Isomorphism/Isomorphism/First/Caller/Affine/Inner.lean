module

public import Isomorphism.First.Caller.Affine.Prepare

@[expose] public section

/-!
# Dialogue and register interfaces inside the radical traversal

The proof uses an enlarged presentation for its induction hypothesis.
Question headers still contain the original generators. In particular
the port and the charged request volume both forget the redundant
identity prefix. The outer frame and the recursive stack are preserved
across every call to the upper solver.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine

open GI.RAM GI.RAM.First.Sweep GI.Tables GI.RAM.First.Affine

variable {d a n : ℕ} {r : Rates} {α : Type}
    (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)

abbrev rates (r : Rates) (a : ℕ) := Fixed.Prefix.rates (Fixed.Prefix.baseRates r a) a

abbrev base := Fixed.Power.presentation (w.firstBase h hf) (w.firstTable h hf) 13

abbrev Replies (r : Rates) := Fixed.Replies (base w h hf) r (w.firstTable h hf)

abbrev Command (r : Rates) (α : Type) := Fixed.Cmd (base w h hf) r (w.firstTable h hf) α

abbrev forward (r : Rates) :=
  Fixed.Power.forward (w.firstBase h hf) r (w.firstTable h hf) 13
    (Fixed.Power.size (w.firstBase h hf) (w.firstTable h hf) 13)

variable (g : Replies w h hf r)

def port (k : ℕ) (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (g : Replies w h hf r) (q : r.Request (base w h hf) (w.firstTable h hf))
    (s t : State) : Prop :=
  (Alternative.Direct.inner k).prepared d s ∧ s.reg 0 = Resolve.raw w h hf (forward w h hf r q) ∧
    t = s.set 0 (Resolve.response w h hf (forward w h hf r q) (g q))

def volume (q : r.Request (base w h hf) (w.firstTable h hf)) :=
  Resolve.volume w h hf (forward w h hf r q)

variable (x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10)

def price (D : Command w h hf r α) :=
  (Orbits.bits w h hf).length + 2 + d + D.localCost g +
    ((D.requests g).map (volume w h hf)).sum + (adjustInput x).length +
    limit (w.firstBase h hf) (w.firstTable h hf) 10

def upperHeader (z : Fixed.Radical.Done (Fixed.task x).image a) :=
  Codec.nat.put x.degree ++ (profile z.toState ++
    (Codec.nat.put (adjustOutput x).length ++ adjustOutput x))

def upperInput (z : Fixed.Radical.Done (Fixed.task x).image a)
    (ρ : RightAction x.acting (Fin n)) (c : Cells x.acting n) :=
  upperHeader w h hf x z ++ (packet x.scope.base ρ c).encode

structure Upper (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : Replies w h hf (rates r a)),
    (∀ q : (rates r a).Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (g q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : IsMulCommutative F.U,
      let z := (prepared r aut hd (Fixed.task x).image F ha).z
      ∀ {n : ℕ} (ρ : RightAction x.acting (Fin n))
        (hb : z.base.group.comap (Fixed.task x).projection.project ≤ ρ.toPerm.ker)
        (c : Cells x.acting n), 1 ≤ n → n ≤ ((w.firstTable h hf).measure (base w h hf))^4 →
        SmallCells w.p c →
        let D := Fixed.Prefix.upper (x := (Fixed.task x).image)
          (Fixed.task x).projection (Fixed.Power.scope x.scope (w.firstTable h hf) 13)
          (Fixed.Prefix.baseRates r a) (w.firstTable h hf) hd (aut d hd) z ρ hb c
        ∀ s, (localPort (deg+14)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
          s.reg (42+deg) = (adjustInput x).reverse →
          LocalRun (port k w h hf g) code (s.set 0 (upperInput w h hf x z ρ c))
            (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
            (A * (price w h hf g x D)^b)

structure Traverse (deg k : ℕ) (r : Rates) (aut : AutFamily a) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (w : Payload) (h : GammaHat d w.baseGroup)
      (hf : w.FaithfulFirst) (g : Replies w h hf (rates r a)),
    (∀ q : (rates r a).Request (base w h hf) (w.firstTable h hf), q.val.Good w.p (g q)) →
    ∀ x : Tables.Residual (w.firstBase h hf) (w.firstTable h hf) 10, x.Valid →
      let F := picked r hd (aut d hd) x
      ∀ ha : IsMulCommutative F.U,
      let P := prepared r aut hd (Fixed.task x).image F ha
      let D := Fixed.Prefix.traverseRows hd (aut d hd) (Fixed.Prefix.merge r hd (aut d hd)) x P
      ∀ s, (localPort (deg+13)).prepared d s → s.reg (30+deg) = Orbits.bits w h hf →
        s.reg (42+deg) = (adjustInput x).reverse →
        LocalRun (port k w h hf g) code (s.set 0 ((request hd x F ha).output r aut))
          (s.set 0 (AdjustedBlock.answer x (D.run g))) (D.requests g)
          (A * (price w h hf g x D)^b)

end GI.Graph.FirstPlans.Frame.Layers.Primitive.Affine


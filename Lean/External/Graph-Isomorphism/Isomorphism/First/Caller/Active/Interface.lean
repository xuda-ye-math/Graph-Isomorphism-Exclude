module

public import Isomorphism.First.Caller.Direct.Labels
public import GIMachine.First.Sweep.Bounded

@[expose] public section

/-!
# A shared active-label dialogue

The input carries the ambient generators in the numbering used on the
wire. The scope generators give simultaneous actions on points and rows.
The original cluster sizes and the active set can differ. Only the mixed
policy reads the width to choose its local method.

A port call records that the extra factor is empty. This lets callers
forward the same ordered trace even when the local presentation was
enlarged for accounting purposes.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Layers.Active

open GI.RAM GI.RAM.First.Sweep GI.Tables
open GI.Faithful (Numbered)

variable {G H : Type} [Group G] [Group H] {d p n m l u : ℕ}
    {R : Numbered d p G} {r : Rates} {t : Tables.Input G}
    (R₀ : Numbered d p G) (S : Fixed.Scope R H)
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
    {τ : RightAction H (Fin l)} {i : Fin l} {P : Layer ρ σ} {A : Finset (Fin n)}

def runtimeWidth : Label.Active P A d u → ℕ
  | .mixed _ => u
  | _ => 0

def input (z : Label.Restriction τ i P A d u) (c : Cells H l) :=
  Codec.nat.put p ++ ((Codec.permutation p).list.put (R₀.gens.map R₀.action) ++
    (Codec.nat.put n ++ (Codec.nat.put m ++
      (Codec.nat.put (Primitive.Nonabelian.modeCode z.mode) ++
        (Codec.nat.put (runtimeWidth z.mode) ++
          ((Codec.nat.vector n).put (fun j => (P.parent j).val) ++
            (List.ofFn (fun j => decide (j ∈ A)) ++
              (Codec.nat.put i.val ++ ((Codec.permutation n).list.put
                (S.base.gens.map ρ.toPerm) ++ (packet S.base τ c).encode)))))))))

def answer (a : Answer H) :=
  (Faithful.Payload.cosetCodec p).option.put (a.map (GeneratorCoset.project S.base.action))

def volume (q : r.Request R t) := q.val.problem.volume (addAuxiliary R₀ q.val.extra)

def port (k : ℕ) (R₀ : Numbered d p G) (f : Fixed.Replies R r t)
    (q : r.Request R t) (s v : State) : Prop :=
  q.val.extra = noExtra d ∧ (Alternative.Direct.inner k).prepared d s ∧
    s.reg 0 = q.val.problem.raw (addAuxiliary R₀ q.val.extra) ∧
    v = s.set 0 (q.val.problem.response (addAuxiliary R₀ q.val.extra) (f q))

structure Solver (deg k : ℕ) where
  code : Block
  A : ℕ
  b : ℕ
  run : ∀ d (hd : 1 ≤ d) {G H : Type} [Group G] [Group H] {p : ℕ}
      (R R₀ : Numbered d p G), R.action = R₀.action →
      (∃ j, R.gens = List.replicate j 1 ++ R₀.gens) →
      ∀ (S : Fixed.Scope R H) (r : Rates) (t : Tables.Input G)
        (f : Fixed.Replies R r t), (∀ q : r.Request R t, q.val.Good p (f q)) →
      ∀ {n m l u : ℕ} {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)}
        {τ : RightAction H (Fin l)} {i : Fin l} {P : Layer ρ σ} {B : Finset (Fin n)}
        (z : Label.Restriction τ i P B d u) (c : Cells H l), SmallCells p c →
      let D := z.solve S r t hd c
      ∀ s, (localPort deg).prepared d s →
        LocalRun (port k R₀ f) code (s.set 0 (input R₀ S z c))
          (s.set 0 (answer S (D.run f))) (D.requests f)
          (A * ((input R₀ S z c).length + 2 + d + D.localCost f +
            ((D.requests f).map (volume R₀)).sum)^b)

end GI.Graph.FirstPlans.Frame.Layers.Active

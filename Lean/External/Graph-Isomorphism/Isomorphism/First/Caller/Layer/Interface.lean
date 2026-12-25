module

public import Isomorphism.First.Caller.Orbit.Resolver

@[expose] public section

/-!
# Wire formats for a primitive hierarchy layer

Both packets retain the faithful columns. The numbered parent map
contains zero-based labels. These data determine the action of every
generator on parents without a choice of abstract group elements.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n)

def columns (X : RightAction G (Fin n)) := R.gens.map (R.action.prod X.toPerm)

def packet (X : RightAction G (Fin n)) (grid : Cells G n) : Tables.Packet :=
  ⟨s,n,columns R X,fun i j => (grid i j).map (GeneratorCoset.project R.action)⟩

def header (X : RightAction G (Fin n)) := First.Request.header (columns R X)

def legend := Codec.nat.put m ++ (Codec.nat.vector n).put (fun i => (p.parent i).val)

def source := legend p ++ (packet R ρ c).encode

def context := header R σ ++ source R p c

structure Parent where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {n m d s : ℕ}
      {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (R : Numbered d s G) (p : Layer ρ σ) (c : Cells G n) (u : State),
    First.low u → First.high k u →
    RunsTo (program k) (u.set 0 (source R p c)) (u.set 0 (context R p c))
      (A k * ((source R p c).length+2)^b)

end GI.Graph.FirstPlans.Frame.Layers

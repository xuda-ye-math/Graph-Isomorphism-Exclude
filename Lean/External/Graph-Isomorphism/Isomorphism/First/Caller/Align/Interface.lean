module

public import GIMachine.First.Align.Raw
public import Isomorphism.First.Caller.Layer.Interface

@[expose] public section

/-!
# Alignment interface from the parent context

An unreachable pair returns the absent tag. A successful transporter
selects the two ordered fibers and supplies both actions of the
Schreier generators. No matching or recursive request is performed.
-/

namespace GI.Graph.FirstPlans.Frame.Layers

open GI.RAM GI.Tables GI.Faithful

variable {G : Type} [Group G] {n m d s : ℕ}
    {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
    (R : Numbered d s G) (p : Layer ρ σ) (a b : Fin m) (c : Cells G n)

def alignInput :=
  Codec.nat.put a.val ++ (Codec.nat.put b.val ++ context R p c)

def alignedRaw (u : G) := (First.Blocks.raw R p a c u).encode

def alignOutput :=
  match transporter R σ a b with
  | none => [false]
  | some z => true :: alignedRaw R p a c z.rep

structure Align where
  program : ℕ → Program
  A : ℕ → ℕ
  b : ℕ
  run : ∀ k {G : Type} [Group G] {n m d s : ℕ}
      {ρ : RightAction G (Fin n)} {σ : RightAction G (Fin m)}
      (R : Numbered d s G) (p : Layer ρ σ) (i j : Fin m) (c : Cells G n) (u : State),
    First.low u → First.high k u →
    RunsTo (program k) (u.set 0 (alignInput R p i j c)) (u.set 0 (alignOutput R p i j c))
      (A k * ((alignInput R p i j c).length+2)^b)

end GI.Graph.FirstPlans.Frame.Layers

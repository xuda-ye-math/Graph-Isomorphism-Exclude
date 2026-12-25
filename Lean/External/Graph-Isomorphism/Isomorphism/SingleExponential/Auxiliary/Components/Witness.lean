module

public import Isomorphism.SingleExponential.Auxiliary.Components.Individual

@[expose] public section

/-!
# Retaining actual matrices after the independent tests

After success on the generators, a prescribed comparison can be
recovered at any visible label. Reusing the evaluator at that label
avoids storing a section on the whole group.
-/

noncomputable section
set_option autoImplicit false

namespace GI.RAM.Auxiliary.SingleExponential.Components

open GI.Auxiliary.Residue GI.Auxiliary.SingleExponential.Components
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches Module

open Formula First First.Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra
open Double
open First.Quartic.Inflation BasisRAM

namespace Comparison

variable {p : ℕ} [Fact p.Prime] {G X W : Type} [Group G] [DecidableEq G]
    [Fintype X] [DecidableEq X] [Ring W] [Algebra (ZMod p) W]
    [Finite W] (q : Comparison p G X W)

abbrev witness (x y : W) (g : G) (h : g ∈ solutions q.P q.R x y) :=
  (q.check x y g).get ((q.check_iff x y g).mpr h)

theorem witness_eq (x y : W) (g : G) (h : g ∈ solutions q.P q.R x y) :
    q.check x y g = some (q.witness x y g h) := (Option.some_get _).symm

theorem pass (x y : W) (g : G) (h : g ∈ solutions q.P q.R x y) :
    Pass q.P q.R x y g (q.witness x y g h).1 (q.witness x y g h).2 :=
  q.check_pass _ _ _ (q.witness_eq x y g h)

abbrev move (z : q.Address) (g : G) := (motion q.P q.R).act z g
abbrev original (z : q.Address) := cut q.P q.R z q.x.val
abbrev desired (z : q.Address) := cut q.P q.R z q.y.val

variable (h : q.individual) (z : q.Address) (g : G)

abbrev sourcePair := q.witness (q.original z) (q.original (q.move z g)) g (h.source z g)
abbrev targetPair := q.witness (q.original z) (q.desired (q.move z g)) g (h.compare z g)

theorem source_pass :
    Pass q.P q.R (q.original z) (q.original (q.move z g)) g
      (q.sourcePair h z g).1 (q.sourcePair h z g).2 :=
  q.pass _ _ _ (h.source z g)

theorem target_pass :
    Pass q.P q.R (q.original z) (q.desired (q.move z g)) g
      (q.targetPair h z g).1 (q.targetPair h z g).2 :=
  q.pass _ _ _ (h.compare z g)

end Comparison

variable {α β : Type} {Γ : Context α} {Δ : Context β} {p : α → ℕ}
    [∀ i, Fact (p i).Prime] {G X W : α → Type} [∀ i, Group (G i)]
    [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
    [∀ i, Ring (W i)] [∀ i, Algebra (ZMod (p i)) (W i)]
variable {q : ∀ i, Comparison (p i) (G i) (X i) (W i)}
variable [∀ i, DecidableEq (G i)] [∀ i, Finite (W i)]

def Matrices (Γ : Context α) (q : ∀ i, Comparison (p i) (G i) (X i) (W i))
    (w : ∀ i, (W i)ˣ × (W i)ˣ) :=
  Word Γ (fun i => vector (q i).ambient.2 (w i).1.val) ∧
  Word Γ (fun i => vector (q i).ambient.2 (w i).2.val)

namespace Presented

variable (h : Presented Γ q)
    (g : ∀ i, G i) (hg : Scan.Table Γ (fun i => (q i).u (g i)))
include h hg

theorem witness (x y : ∀ i, W i) (e : ∀ i, g i ∈ solutions (q i).P (q i).R (x i) (y i))
    (hx : Word Γ (fun i => vector (q i).ambient.2 (x i)))
    (hy : Word Γ (fun i => vector (q i).ambient.2 (y i))) :
    Matrices Γ q (fun i => (q i).witness (x i) (y i) (g i) (e i)) :=
  pair_values (h.check g hg x y hx hy) _ (fun i => (q i).witness_eq _ _ _ (e i))

variable (e : ∀ i, (q i).individual) {z : ∀ i, (q i).Address} (u : Marked Γ q z)
include u

theorem sourcePair :
    Matrices Γ q (fun i => (q i).sourcePair (e i) (z i) (g i)) :=
  h.witness g hg _ _ (fun i => (e i).source (z i) (g i))
    (u.cut h.toView _ h.source) ((h.move u g hg).cut h.toView _ h.source)

theorem targetPair :
    Matrices Γ q (fun i => (q i).targetPair (e i) (z i) (g i)) :=
  h.witness g hg _ _ (fun i => (e i).compare (z i) (g i))
    (u.cut h.toView _ h.source) ((h.move u g hg).cut h.toView _ h.target)

end Presented
end GI.RAM.Auxiliary.SingleExponential.Components

module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Cases
public import Isomorphism.First.Quartic.Restriction.Size
public import GIMachine.First.Quartic.LabelStack.Visit

@[expose] public section

/-!
# Recursive bounds for the physical restriction trace

A single size bound controls the serialized profile, the faithful
degree and the two expanded sides. A terminal uses its original
point and has exactly one local instruction.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Interpreter

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic GI.RAM.First.Quartic.LabelStack
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label

open GI.RAM.First.Quartic.Restriction

variable (D : Problem) {M K : Subgroup D.H} {I J : Type} {n : ℕ}

abbrev worker (A : Scheme D.H M K) [DecidableEq I] [DecidableEq J] :=
  A.run (I := I) (J := J) D.S D.x.r D.x.t D.hd

def Covers (n : ℕ) (A : Scheme D.H M K) : Prop :=
  (2 ≤ n ∧ D.x.s + 1 ≤ n) → (header D).length ≤ n → (LabelScheme.profile D.base A).length ≤ n →
  ∀ {I J : Type} [DecidableEq I] [DecidableEq J]
    (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J),
    L.rows.length * A.expansion ≤ n → B.rows.length * A.expansion ≤ n → Small D.x.s c →
    Trace (steps D) (LabelStack.width n)
      (start (envelope D.base L B c (header D) (LabelScheme.profile D.base A)))
      (wire D ((worker D A L B c).run D.x.f))
      ((worker D A L B c).requests D.x.f) (price n A.nodes (L.volume B))

theorem entry_size (A : Scheme D.H M K) (hbase : 2 ≤ n ∧ D.x.s + 1 ≤ n)
    (hh : (header D).length ≤ n) (ha : (LabelScheme.profile D.base A).length ≤ n)
    (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J)
    (hl : L.rows.length * A.expansion ≤ n) (hr : B.rows.length * A.expansion ≤ n)
    (hc : Small D.x.s c) :
    (start (envelope D.base L B c (header D)
      (LabelScheme.profile D.base A))).length ≤ LabelStack.width n :=
  start_size hh ha (rect_size D.base L B c hbase.1 hbase.2
    (L.original_bound A hl) (B.original_bound A hr) hc)

theorem reply_size (A : Scheme D.H M K) (hbase : 2 ≤ n ∧ D.x.s + 1 ≤ n)
    [DecidableEq I] [DecidableEq J] (L : Side D.H I) (B : Side D.H J) (c : Grid D.H I J) :
    (wire D ((worker D A L B c).run D.x.f)).length ≤ n^7 :=
  GI.Graph.FirstPlans.Frame.Layers.Primitive.display_length D.base _
    (A.compact D.S D.x.r D.x.t D.hd D.x.f L B c) hbase.2 hbase.1

theorem Covers.point (j : Fin D.n) (fix : M ≤ D.ρ.stabilizer j)
    (detect : K ⊓ D.ρ.stabilizer j ≤ M) :
    Covers D n (.point (M := M) (K := K) ⟨D.n,D.ρ,j,fix,detect,D.m,D.σ,D.P⟩) := by
  intro hb hh ha I J _ _ L B c hl hr hc
  let t : Leaf D := ⟨M,K,j,fix,detect,I,J,L,B,c,hc⟩
  have hx := entry_size D (.point t.point) hb hh ha L B c hl hr hc
  have cert := Trace.done hx (initial (enter D) (finish D) (point_enter t))
  rw [worker,Scheme.run,Scheme.nodes]
  exact cert.raise (fixed_cost hb.1 (L.volume_pos B) le_rfl)

end GI.Quartic.TableRAM.Primitive.Labelled.Interpreter


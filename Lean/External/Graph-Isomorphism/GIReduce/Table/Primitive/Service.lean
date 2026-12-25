module

public import GIReduce.Table.Listed.Merge
public import GIReduce.Table.Block.SearchCost

@[expose] public section

/-!
# The remaining primitive block operation in T2

The source and target parents have already been aligned by u. Only the
stabilizer of the source parent acts on its children. Its image is primitive,
the child count exceeds d, and listing the whole image exceeded the
selected polynomial cap. No service is called on smaller images, on short
blocks, on intransitive row sets or on the surrounding hierarchy.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

def imageCap (k : ℕ) : Monomial := ⟨k + 1, k + 1⟩

variable {G : Type} [Group G] {s d k : ℕ} (R : Numbered d s G)
    (t : Tables.Input G)

def limit (k : ℕ) := (imageCap k).eval (Scales.mk d).P (t.measure R)

theorem limit_pos : 1 ≤ limit R t k :=
  (imageCap k).pos (Scales.mk d).P_pos (lt_of_lt_of_le (by decide) (t.min_measure R))

structure Residual (k : ℕ) where
  n : ℕ
  m : ℕ
  source : RightAction G (Fin n)
  target : RightAction G (Fin m)
  p : Layer source target
  rows : n ≤ t.rows
  a : Fin m
  primitive : (p.children a).action.Primitive
  large : d < (p.children a).points.length
  order : limit R t k < Nat.card (p.children a).action.toPerm.range
  c : Cells G n
  u : G

namespace Residual

variable {R t} (x : Residual R t k)

def solutions := x.p.table (entries x.c) x.a (x.target.act x.a x.u)

def Valid := Compatible x.source (entries x.c) ∧ SmallCells s x.c

theorem closed (h : x.Valid) : TernaryClosed x.solutions :=
  (x.p.compatible h.1).ternary.entry _ _

end Residual

structure PrimitiveService (r : Rates) (d k : ℕ) where
  expand {G : Type} [Group G] {s : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (x : Residual R t k) : One.Dialogue r R t

namespace PrimitiveService

variable {r : Rates} (M : PrimitiveService r d k)

def Correct :=
  ∀ {G : Type} [Group G] {s : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (x : Residual R t k)
    (f : ∀ q : r.Request R t, q.val.Reply),
    x.Valid → Orbit.Valid f (M.expand R t x) →
      Exact ((M.expand R t x).run f) x.solutions ∧ Compact s ((M.expand R t x).run f)

def Priced :=
  ∀ {G : Type} [Group G] {s : ℕ}
    (R : Numbered d s G) (t : Tables.Input G) (x : Residual R t k)
    (f : ∀ q : r.Request R t, q.val.Reply),
    SmallCells s x.c →
      Query.Within (fun q => q.val.measure R) f (M.expand R t x)
        (r.limits (Scales.mk d) (t.measure R))

end PrimitiveService

end GI.Tables

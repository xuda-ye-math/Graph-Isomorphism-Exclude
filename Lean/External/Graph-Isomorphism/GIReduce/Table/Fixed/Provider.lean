module

public import GIReduce.Table.Fixed.Alignment

@[expose] public section

/-!
# Structural input to a residual primitive merge

The provider receives only numbered group generators, the permutation
action, and the ambient size bound. It receives no table cells, target
transporter, colors or solver. Its output has the exact kernel and top
as endpoints and a verified chief step at each adjacent pair.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.Bound

structure Task (d k s : ℕ) (H : Type) [Group H] where
  base : Numbered d s H
  length : base.gens.length ≤ s ^ 2
  N : ℕ
  min_size : 16 ≤ N
  faithful_size : s ≤ N
  b : ℕ
  rows : b ≤ N
  action : RightAction H (Fin b)
  primitive : action.Primitive
  large : d < b
  order : (imageCap k).eval (Scales.mk d).P N < Nat.card action.toPerm.range

variable {H G : Type} [Group H] [Group G] {s d k : ℕ} {R : Numbered d s G}
    {t : Tables.Input G}

def task (x : Residual R t k) : Task d k s x.acting where
  base := x.scope.base
  length := x.scope.length
  N := t.measure R
  min_size := t.min_measure R
  faithful_size := by have := t.header R; omega
  b := x.degree
  rows := le_trans ((x.p.count_le _).trans x.rows) (by have := t.header R; omega)
  action := x.action
  primitive := x.primitive
  large := x.large
  order := x.order

structure Provider (d k : ℕ) where
  build {H : Type} [Group H] {s : ℕ} (x : Task d k s H) :
    Chain H s x.action.toPerm.ker × ℕ

namespace Provider

variable (P : Provider d k)

def Priced (r : Rates) :=
  ∀ {H : Type} [Group H] {s : ℕ} (x : Task d k s H),
    (P.build x).2 ≤ r.localPrice.work.eval (Scales.mk d).P x.N

def AbelianBound :=
  ∀ {H : Type} [Group H] {s : ℕ} (x : Task d k s H), (P.build x).1.sizes.prod ≤ x.N ^ 4

def MultiplicityBound :=
  ∀ {H : Type} [Group H] {s : ℕ} (x : Task d k s H), (P.build x).1.narrow x.N

end Provider

end GI.Tables.Fixed

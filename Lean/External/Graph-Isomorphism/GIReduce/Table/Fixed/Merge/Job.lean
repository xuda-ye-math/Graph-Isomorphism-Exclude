module

public import GIReduce.Table.Fixed.Merge.Order

@[expose] public section

/-!
# A single aligned nonabelian merge

Package the child action and its known upper orbit with the original
cell entries. Compress the source parent stabilizer before computing
its permutation image. Listing that image is reserved for the selected
branches. Its exact cardinality is known before the selection.
-/

namespace GI.Tables.Fixed

open GI.Faithful GI.ChiefStep

structure Job (s : ℕ) (H : Type) [Group H] where
  n : ℕ
  B : Subgroup H
  U : Subgroup H
  [lower : B.Normal]
  [upper : U.Normal]
  factor : Factor s B U
  nonabelian : ¬ IsMulCommutative (sectionGroup B U)
  source : RightAction H (Fin n)
  kernel : B ≤ source.toPerm.ker
  a : Fin (factor.orbits source).count
  u : H
  c : Cells H n

attribute [instance] Job.lower Job.upper

namespace Job

variable {G H : Type} [Group G] [Group H] {s n d : ℕ}
    {R : Numbered d s G} (x : Job s H) (S : Scope R H)

def ofFactor {B U : Subgroup H} [B.Normal] [U.Normal] (A : Factor s B U)
    (hn : ¬ IsMulCommutative (sectionGroup B U)) (ρ : RightAction H (Fin n))
    (hb : B ≤ ρ.toPerm.ker) (a : Fin (A.orbits ρ).count) (u : H) (c : Cells H n) :
    Job s H where
  n := n
  B := B
  U := U
  factor := A
  nonabelian := hn
  source := ρ
  kernel := hb
  a := a
  u := u
  c := c

abbrev layer := x.factor.orbits x.source
abbrev p := x.layer.layer
abbrev acting := x.layer.action.stabilizer x.a
abbrev children := x.p.children x.a
abbrev degree := x.children.points.length
abbrev action := x.children.action

def solutions := x.p.table (entries x.c) x.a (x.layer.action.act x.a x.u)

def localBase := (Scope.stabilizer S.base x.layer.action x.a).base

theorem gens_bound : (x.localBase S).gens.length ≤ s ^ 2 :=
  (Scope.stabilizer S.base x.layer.action x.a).length

def order := Image.order x.action (x.localBase S).gens

theorem order_exact : x.order S = Nat.card x.action.toPerm.range :=
  Image.order_exact _ _ (x.localBase S).generated

def reps := Image.all x.action (x.localBase S).gens (x.localBase S).generated

theorem covers : Image.Covers x.action (x.reps S) := Image.all_cover _ _ _

theorem count : (x.reps S).length = x.order S :=
  (Image.all_length _ _ _).trans (x.order_exact S).symm

def setupUnits := x.layer.count * (2 * S.base.gens.length) + (x.degree + 1) * (s ^ 2 + 1)

def scanUnits := Bounded.reserve (x.order S) (x.localBase S).gens.length

theorem work_le :
    Bounded.work (Image.action x.action) 1 (x.localBase S).gens (x.order S) ≤ x.scanUnits S := by
  apply Bounded.work_le _ _ _ _ le_rfl
  rw [x.order_exact]
  exact Nat.card_pos

end Job

end GI.Tables.Fixed

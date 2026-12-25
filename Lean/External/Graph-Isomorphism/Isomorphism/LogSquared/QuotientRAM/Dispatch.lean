module

public import Isomorphism.LogSquared.QuotientRAM.Aligned
public import Isomorphism.LogSquared.QuotientRAM.Elementary
public import Isomorphism.LogSquared.SeriesRAM.Test

@[expose] public section

/-! # Reading either type of chief factor from two consecutive computed terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 4500

namespace GI.LogSquared.QuotientChief
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Labels
open GI.Faithful GI.Vector.Affine GI.FiniteAlgebra GI.Service
open GI.RAM.First.Quartic.Inflation
open GI.Vector.Affine.Frame.Chief GI.RAM.Quartic
open scoped _root_.Classical

variable {m : ℕ} (c : Cover (Fin m))

open GI.Tables GI.Tables.Fixed GI.ChiefStep
namespace Dispatch

def low (j : ℕ) : Cover (Fin m) where
  group := c.group
  generators := c.generators
  generated := c.generated
  denominator := (stage c j).group
  normal := (stage c j).normal
  relations := (stage c j).gens
  denominator_generated := (stage c j).generated

abbrev high (j : ℕ) : Subgroup c.group := (stage c (j+1)).group

def comm (j : ℕ) :=
  IsMulCommutative (sectionGroup (low c j).denominator (high c j))

def commons : Scope (numbered c) c.group :=
  ⟨MonoidHom.id _,id,fun _ => rfl,c.generators,c.generated⟩

def factor (j : Fin (length c)) :
    GI.Tables.Fixed.Factor m (stage c j).group (stage c (j.val+1)).group where
  lower := (stage c j).gens
  upper := (stage c (j.val+1)).gens
  low := (stage c j).generated
  high := (stage c (j.val+1)).generated
  lower_length := (stage c j).short.trans (Nat.pow_le_pow_left (Fintype.card_fin m).le _)
  upper_length := (stage c (j.val+1)).short.trans (Nat.pow_le_pow_left (Fintype.card_fin m).le _)
  chief := link c j.isLt

theorem test {d t : ℕ} {G H : Type} [Group G] [Group H] {R : Numbered d t G}
    (S : Scope R H) {B U : Subgroup H} [B.Normal] [U.Normal]
    (A : GI.Tables.Fixed.Factor t B U) :
    listGroup (NormalList.commutators A.upper A.upper) ≤ listGroup A.lower ↔
      IsMulCommutative (sectionGroup B U) := by
  rw [← A.test_iff S,GI.Tables.Fixed.Factor.test,List.all_eq_true]
  simp only [Fibers.member_spec S.base A.lower]
  rw [listGroup,Subgroup.closure_le]
  exact ⟨fun h a ha => h ha,fun h _ ha => h _ ha⟩

theorem criterion (j : Fin (length c)) :
    listGroup (NormalList.commutators (factor c j).upper (factor c j).upper) ≤
      listGroup (factor c j).lower ↔ comm c j.val :=
  @test m m c.group c.group _ _ (numbered c) (commons c)
    _ _ (stage c j).normal (stage c (j.val+1)).normal (factor c j)

def elementary (j : Fin (length c)) (h : comm c j.val) : Abelian (low c j) where
  group := high c j
  normal := (stage c (j.val+1)).normal
  gens := (stage c (j.val+1)).gens
  generated := (stage c (j.val+1)).generated
  chief := link c j.isLt
  comm := h

def product (j : Fin (length c)) (h : ¬ comm c j.val) : Piece (low c j) where
  group := high c j
  normal := (stage c (j.val+1)).normal
  gens := (stage c (j.val+1)).gens
  generated := (stage c (j.val+1)).generated
  chief := link c j.isLt
  nonabelian := h

end Dispatch

end GI.LogSquared.QuotientChief
end

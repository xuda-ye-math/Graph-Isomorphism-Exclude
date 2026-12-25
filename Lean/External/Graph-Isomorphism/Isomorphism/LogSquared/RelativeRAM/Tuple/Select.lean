module

public import Isomorphism.LogSquared.RelativeRAM.Tuple.Split

@[expose] public section

/-! # Reading a ladder for any winning tag, including a quadratic payload -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeTuplePlay
open GI.LogSquared.Wide.Wire.TuplePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open ModelPlay Star.Residual GI.RAM.Quartic
variable {q : α → Quest} {xs : ∀ i, List (q i).X} {g : ∀ i, (q i).d.G}

open MatchPlay RelativePowerPlay RelativeCosetPlay
variable {t : α → Tag} {z : ∀ i, Models.Answer (target (t i)).rows.length}

section
variable {F : Type} {k : ℕ} (y : Models.Tag F k)

theorem zero (h : kind y = 0) : y = .sl := by cases y <;> simp_all [kind]
theorem one (h : kind y = 1) : y = .sp := by cases y <;> simp_all [kind]
theorem two (h : kind y = 2) : y = .su := by cases y <;> simp_all [kind]

theorem other (b : Format) (x : Models.Tag b.K k)
    (h : kind x ≠ 0) (g : kind x ≠ 1) (r : kind x ≠ 2) :
    x = .quad (payload (b := b) x) := by
  cases x <;> simp_all [kind,payload]
end

namespace Winner
variable (w : Winner Γ t z)
include w

theorem more (h : ∀ i, kind (z i).2 ≠ 0) (g : ∀ i, kind (z i).2 ≠ 1) :
    RelativeClassPlay.Access Γ t := by
  let P := fun i => kind (z i).2 = 2
  apply select (P := P) (w.kind_test 2)
  · exact (w.restrict P).unitary fun i => two _ i.property
  exact (w.restrict (fun i => ¬ P i)).orthogonal fun i =>
    other (Format.ofTrial (z i.val).1) (z i.val).2 (h i.val) (g i.val) i.property

theorem rest (h : ∀ i, kind (z i).2 ≠ 0) : RelativeClassPlay.Access Γ t := by
  let P := fun i => kind (z i).2 = 1
  apply select (P := P) (w.kind_test 1)
  · exact (w.restrict P).symplectic fun i => one _ i.property
  exact (w.restrict (fun i => ¬ P i)).more (fun i => h i.val) (fun i => i.property)

theorem access : RelativeClassPlay.Access Γ t := by
  let P := fun i => kind (z i).2 = 0
  apply select (P := P) (w.kind_test 0)
  · exact (w.restrict P).special fun i => zero _ i.property
  exact (w.restrict (fun i => ¬ P i)).rest fun i => i.property

end Winner

end GI.LogSquared.Wide.Wire.RelativeTuplePlay
end

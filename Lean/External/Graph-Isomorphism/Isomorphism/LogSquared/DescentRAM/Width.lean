module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import Isomorphism.LogSquared.DescentRAM.Steps

@[expose] public section

/-!
# A uniform bound on the saved affine frames

Only input widths and generator counts enter this bound. No estimate
on the cardinality of the underlying module is needed.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3300
set_option maxHeartbeats 850000

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
open GI.LogSquared.Wide

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

variable {α β : Type} {Γ : Formula.Context α}

open GI.Faithful GI.RAM.First.Quartic.Inflation

variable {a : Root}

namespace Root

variable (a : Root)

def cap := a.n^12 + a.q.d + 2

def reserve := 8 * a.cap^16 + 8

theorem two : 2 ≤ a.cap := by unfold cap; omega

theorem prime : a.q.p + 1 ≤ a.cap := by
  have : a.q.p ≤ a.q.d := a.bounded.characteristic
  unfold cap
  omega

theorem enough : a.n^6 + 1 ≤ a.cap := by
  have := a.bounded.large
  have := Nat.pow_le_pow_right (by omega : 0 < a.n) (by decide : 6 ≤ 12)
  unfold cap
  omega

theorem size : a.q.n + 1 ≤ a.cap :=
  (Nat.add_le_add_right a.bounded.degree 1).trans a.enough

end Root

namespace Node

variable (b : Node a)

theorem input_size : b.input.length ≤ a.cap^16 :=
  Affine.packet_bound b.act b.x a.two a.prime a.size
    ((Nat.add_le_add_right b.bounds.width 1).trans a.enough)
    (b.bounds.gens.trans (by unfold Root.cap; omega))

theorem output_size : b.output.length ≤ a.cap^16 := by
  have ht := a.two
  unfold output
  cases he : b.result.data with
  | none => exact Nat.one_le_pow _ _ (by omega)
  | some z =>
    have hl := b.result.short z he
    erw [Nat.card_eq_fintype_card,b.view.size] at hl
    have hm := Size.one ((Nat.le_succ _).trans a.size)
    have hw := Size.list (Codec.permutation a.q.n) (z.generators.map b.act) ht
      (by rw [List.length_map]; exact hl.trans (Size.mul hm hm) :
        (z.generators.map b.act).length ≤ a.cap^2)
      (by decide : 1 ≤ 2) (fun g _ => Size.permutation a.size g)
    change (true :: ((Codec.permutation a.q.n).list.put (z.generators.map b.act) ++
      (Codec.permutation a.q.n).put (b.act z.rep))).length ≤ _
    rw [List.length_cons,List.length_append]
    exact Size.up ht (Size.add ht (Size.plus ht hw (Size.permutation a.size _))
      (Nat.one_le_pow _ _ (by omega))) (by decide)

theorem input_bound : (Tape.call b.input).length ≤ a.reserve := by
  rw [Tape.call,Tape.header_length,Root.reserve]
  have := b.input_size
  omega

theorem output_bound : (Tape.back b.output).length ≤ a.reserve := by
  rw [Tape.back,Tape.header_length,Root.reserve]
  have := b.output_size
  omega

end Node

namespace Fork

variable (t : Fork a)

theorem row_size : t.rows.length ≤ a.cap^16 := by
  have hw : t.b.M.width ≤ a.cap :=
    t.b.bounds.width.trans ((Nat.le_succ _).trans a.enough)
  exact Size.up a.two (Affine.rows_bound t.b.M.coords a.two
    ((Nat.le_succ _).trans a.prime) ((le_max_right _ _).trans hw)
    t.C.rows (t.C.short.trans hw)) (by decide)

theorem keep_bound : (Tape.call t.keep).length ≤ a.reserve := by
  rw [Tape.call,Tape.header_length,keep,Labels.pair_length,Root.reserve]
  have := t.b.input_size
  have := t.row_size
  omega

theorem Hit.carry_bound {t : Fork a} (h : t.Hit) :
    (Tape.back h.carry).length ≤ a.reserve := by
  rw [Tape.back,Tape.header_length,Hit.carry,List.length_append,Codec.nat_length,Root.reserve]
  have := Size.up a.two (Size.permutation a.size (t.b.act h.z.rep)) (by decide : 2 ≤ 16)
  have := Size.up a.two (Size.one a.size) (by decide : 1 ≤ 16)
  omega

end Fork

end GI.Quartic.Large.Linear.Jobs.VectorRAM.WideTraversal
end

module

public import GIReduce.Bound.LogSquared.Chief.Test

@[expose] public section

/-!
# The perfect step at the squared-log rate

Only the actual conjugation action is used. Its kernel is the
centralizer. Inside the current normal layer this kernel is trivial,
so equality of the images gives the next pair invariant.
-/

set_option autoImplicit false
namespace GI.LogSquared.Chief
open GI.Faithful GI.Faithful.Layer
open GI.LogSquaredBudget (domain coefficient sum product power)
variable {d j k N a b c e : ℕ} {t : TopQuestion d} {B U : Slice t.J}
open GI.Faithful.Inflated GI.FiniteAlgebra.Transport

variable (K : Cyclic.Block) {w : PerfectStep B U} (R : w.Action a) (z : t.AtSlice U)

def compare (N : ℕ) : t.AtSlice B :=
  match hh : z.data.answer with
  | none => reject w.chief.strict.le z hh
  | some x =>
    let p := packet R x N
    let s := Chief.test K p (two R x N)
    let y := restore (number t R N) (Inflated.image t R) x t.faithful t.faithful_injective s
    ⟨⟨y,z.data.visits + LogSquared.scale p.degree^K.fee⟩,by
      intro u
      rw [restore_exact _ _ _ _ _ _ (good K p (two R x N))]
      have hq := z.exact u
      rw [hh] at hq
      constructor
      · rintro ⟨hx,hf⟩
        obtain ⟨hl,hr,hu⟩ := hq.mp hx
        exact ⟨hl,hr,(image_iff t R hu).mp hf⟩
      · rintro ⟨hl,hr,hb⟩
        have hu : t.quotient U u.1 = t.quotient U u.2 :=
          congrArg (Wreath.map (Fin t.q) (B.passage U w.chief.strict.le)) hb
        exact ⟨hq.mpr ⟨hl,hr,hu⟩,(image_iff t R hu).mpr hb⟩⟩

theorem compare_length {x} (hx : (compare K R z N).data.answer = some x) :
    x.generators.length ≤ t.measure^108 := by
  unfold compare at hx
  split at hx
  · contradiction
  exact (restore_length _ _ _ _ _ _ hx).trans
    ((Nat.pow_le_pow_left (show t.points+t.points ≤ 4*t.points by omega) _).trans t.step_cap)

def fee (k c : ℕ) := coefficient (k+2+1) c

theorem compare_cost (hq : t.q = 1) (hn : R.n ≤ Listed.limit d N k) :
    (compare K R z N).data.visits ≤ z.data.visits +
      LogSquaredBudget (fee k K.fee) (128 * fee k K.fee) N d := by
  unfold compare
  split
  · exact Nat.le_add_right _ _
  rename_i x _
  exact Nat.add_le_add_left (Listed.fee_limit (short R x hq hn) K.fee) _

end GI.LogSquared.Chief

module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.ShortBlocks
public import GIMachine.First.Scan.Iterate
public import GIMachine.First.Listed.Pack.Word

@[expose] public section

/-!
# The precise image cutoff and the ordered lifted list

The work scale bounds the computation of the smaller cutoff. The
search still uses the original cutoff and the original generator
order. It keeps the faithful and child columns of each lift together.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Blocks.Greedy
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem Header.price (h : Header Γ x) (hd : ∀ i, 5 ≤ (x i).d) :
    Num Γ (fun i => (Scales.mk (x i).d).P) := by
  apply (Cap.capped h.scale (Cap.square h.degree)).congr
  intro i
  apply min_eq_right
  apply le_trans _ (request_le_work (x i).d)
  apply Nat.pow_le_pow_right (by decide)
  exact Nat.pow_le_pow_left ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    (degree_pow (hd i))) _

theorem Header.limit (h : Header Γ x) (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ) :
    Num Γ (fun i => Tables.limit (x i).R (x i).t k) :=
  (Cap.fixed_power (h.price hd) (k+1)).mul
    (Cap.fixed_power ((Num.const Γ 16).add h.input.length) (k+1))

namespace Focus

variable {x : Session} (z : Focus x) (k : ℕ)

abbrev Lifts := List (z.σ.stabilizer z.a)
abbrev scan := z.p.scan x.R z.a x.t k
abbrev columns (l : z.Lifts) := First.Listed.Pack.pairs x.R z.p z.a l

theorem scanned :
    Scan.state z.raw.stabilizers (Tables.limit x.R x.t k) (Tables.limit x.R x.t k) =
      (z.scan k).map z.columns := by
  let g := x.R.action.comp (z.σ.stabilizer z.a).subtype
  exact Scan.state_eq (z.p.children z.a).action g
    (Layer.stabilizerList x.R z.σ z.a) (Tables.limit x.R x.t k)

end Focus

namespace Selected

variable (h : Selected Γ x z)

include h

theorem size : Num Γ (fun i => (x i).s) := (read (x := x) h.input).1.degree

theorem stabilizers : Scan.Batch Γ (fun i => (z i).raw.stabilizers) := by
  let v := fun i => (z i).instanceData
  have b : Word Γ (fun i => (v i).wire) := h.raw
  exact (Restrict.before_word (columns_word b) (matrix_word b)).congr
    (fun i => Restrict.before_append _ _)

theorem scan (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ) :
    Scan.Optional Γ (fun i => ((z i).scan k).map (z i).columns) := by
  have out := Scan.optional_result h.size h.arity (h.toHeader.limit hd k) h.stabilizers
  exact Word.congr out (fun i => congrArg
    (Tables.Packet.columnCodec (x i).s (z i).q).list.option.put ((z i).scanned k))

theorem overflow (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ) :
    Num Γ (fun i => Image.bit ((z i).scan k = none)) :=
  emptyBit (z := fun i => (z i).scan k) (fun i l =>
    (Tables.Packet.columnCodec (x i).s (z i).q).list.option.put (l.map (z i).columns))
    (h.scan hd k) (fun _ => rfl) (fun _ _ => rfl)

theorem lifts (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ)
    (l : ∀ i, (z i).Lifts) (e : ∀ i, (z i).scan k = some (l i)) :
    Scan.Batch Γ (fun i => (z i).columns (l i)) := by
  apply Word.congr (Scan.Optional.batch (h.scan hd k))
  intro i
  dsimp only
  rw [e i]
  rfl

end Selected
end GI.Quartic.TableRAM


module

public import Isomorphism.First.Enumeration.Table.Reduction
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Dispatch

@[expose] public section

/-!
# Computing and applying the image cutoff

The selected child grid has two cases. A short block runs one wreath
question after matching. On a longer block the scan uses the original
cutoff, computed from the request scale in the header.
An overflow invokes exactly the original residual routine.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Graph.FirstPlans.Frame.Layers (alignInput alignOutput alignedRaw)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)

variable {α β : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

structure EnumerationSelected (Γ : Context α) (x : α → Session) (z : ∀ i, Focus (x i)) : Prop
    extends EnumerationHeader Γ x where
  board : Word Γ (fun i => (z i).board.word)
  left : Num Γ (fun i => (z i).a.val)
  right : Num Γ (fun i => (z i).b.val)

namespace EnumerationSelected

variable (h : EnumerationSelected Γ x z)

include h

theorem weaken {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    EnumerationSelected Δ (fun i => x (e i)) (fun i => z (e i)) :=
  ⟨h.toEnumerationHeader.weaken inc,h.board.weaken inc,h.left.weaken inc,h.right.weaken inc⟩

theorem reindex (e : β → α) :
    EnumerationSelected (Γ.reindex e) (fun i => x (e i)) (fun i => z (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

theorem pair : Word Γ (fun i => (z i).pair.wire) := by
  let h₂ := fun i => (z i).large
  have cl := Session.Board.labels h₂ h.board
  have up := Session.Board.induced h₂ h.board
  exact (h.left.put.append (h.right.put.append (up.append (cl.append h.board)))).congr
    (fun i => (wire_eq (x i).R (z i).p (z i).a (z i).b (z i).c).symm)

theorem raw : Word Γ (fun i => (z i).raw.encode) := by
  have out := First.Align.Bundle.output_word (z := fun i => (z i).pair) h.pair
  apply (out.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).paired]
  rfl

theorem arity : Num Γ (fun i => (z i).q) :=
  (h.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

end EnumerationSelected
end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First.Blocks GI.RAM.First.Blocks.Greedy
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

namespace EnumerationSelected

variable (h : EnumerationSelected Γ x z)

include h

theorem matched : Word Γ (fun i => (z i).matched) := by
  let v := fun i => (z i).instanceData
  have w : Word Γ (fun i => (v i).wire) := h.raw
  have front := leading_word w
  have body := body_word w
  have t := walk_word w
  apply (t.iteTop ((Word.bit Γ true).append
    (front.append ((current_word t).append body))) (Word.bit _ false)).congr
  intro i
  exact (emitReply_eq (v i)).trans (congrArg (Greedy.reply (v i)) (z i).foundMatching)

theorem missing : Num Γ (fun i => First.Image.bit ((z i).permutation = none)) :=
  emptyBit (z := fun i => (z i).permutation) (fun i => Greedy.reply (z i).instanceData)
    h.matched (fun _ => rfl) (fun _ _ => rfl)

theorem filled (π : ∀ i, Perm (z i).q) (e : ∀ i, (z i).permutation = some (π i)) :
    Word Γ (fun i => ((z i).filled ((z i).grid.success (e i))).encode) := by
  apply (h.matched.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).witness (π i) (e i)]
  rfl

end EnumerationSelected
end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem EnumerationSelected.send (data : EnumerationSelected Γ x z) (h : ∀ i, (z i).q ≤ (x i).d)
    (a : ∀ i, (z i).grid.Assignment) (word : Word Γ (fun i => ((z i).filled (a i)).encode))
    (live : Ready Γ x (fun i => (z i).send (h i) (a i))) :
    Executes Γ x (fun i => (z i).send (h i) (a i)) := by
  let r := fun i => (z i).wreath (h i) (a i)
  let w := fun i => (z i).request (h i) (a i)
  have view := Blocks.readable word
  have pack := wreathPacket (fun i => (x i).R) r live.degree data.arity live.gens
    ((Blocks.left_word view).congr (fun i => (z i).left (a i)))
    ((Blocks.right_word view).congr (fun i => (z i).right (a i)))
  have call := live.port (Δ := Γ) id id (fun _ _ => rfl) w (fun _ => List.mem_cons_self ..) pack
  have done := Plays.finish call
    (v := fun i => (x i).result ((z i).send (h i) (a i))) (by
      intro β e ans
      exact wreathRecover (fun i => (x (e i)).R) (fun i => r (e i))
        (live.degree.reindex e) (data.arity.reindex e)
        (fun i => (x (e i)).f (w (e i))) ans)
  exact Plays.congr done (fun i => ((z i).one _ _).symm) (fun _ => rfl)

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ} {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem EnumerationSelected.short (data : EnumerationSelected Γ x z)
    (hd : ∀ i, 5 ≤ (x i).d) (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (h : ∀ i, (z i).q ≤ (x i).d)
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  apply Plays.option (z := fun i => (z i).permutation) data.missing
  · intro β e miss
    apply Plays.congr (Plays.done (Word.bit (Γ.reindex e) false))
    · intro i
      dsimp only
      rw [(z (e i)).failure (hd (e i)) (U (e i)) (h (e i)) (miss i)]
      rfl
    · intro i
      dsimp only
      rw [(z (e i)).failure (hd (e i)) (U (e i)) (h (e i)) (miss i)]
      rfl
  intro β e π found
  let a := fun i => (z (e i)).grid.success (found i)
  have eq := fun i => (z (e i)).success (hd (e i)) (U (e i)) (h (e i)) (π i) (found i)
  have port := (live.reindex e).restrict
    (fun i => (x (e i)).used ((z (e i)).send (h (e i)) (a i))) (by
      intro i w hw
      dsimp only
      rw [eq i]
      exact hw)
  have showInput := (data.reindex e).filled π found
  have run := (data.reindex e).send (fun i => h (e i)) a showInput port
  apply Plays.congr run
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Blocks.Greedy
open GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem EnumerationHeader.price (h : EnumerationHeader Γ x) (_hd : ∀ i, 5 ≤ (x i).d) :
    Num Γ (fun i => (Scales.mk (x i).d).P) := h.scale

theorem EnumerationHeader.limit (h : EnumerationHeader Γ x) (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ) :
    Num Γ (fun i => Tables.limit (x i).R (x i).t k) :=
  (Cap.fixed_power (h.price hd) (k+1)).mul
    (Cap.fixed_power ((Num.const Γ 16).add h.input.length) (k+1))

namespace EnumerationSelected

variable (h : EnumerationSelected Γ x z)

include h

theorem size : Num Γ (fun i => (x i).s) := (read (x := x) h.input).1.degree

theorem stabilizers : Scan.Batch Γ (fun i => (z i).raw.stabilizers) := by
  let v := fun i => (z i).instanceData
  have b : Word Γ (fun i => (v i).wire) := h.raw
  exact (Restrict.before_word (columns_word b) (matrix_word b)).congr
    (fun i => Restrict.before_append _ _)

theorem scan (hd : ∀ i, 5 ≤ (x i).d) (k : ℕ) :
    Scan.Optional Γ (fun i => ((z i).scan k).map (z i).columns) := by
  have out := Scan.optional_result h.size h.arity (h.toEnumerationHeader.limit hd k) h.stabilizers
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

end EnumerationSelected
end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem EnumerationSelected.listed (data : EnumerationSelected Γ x z) (hd : ∀ i, 1 ≤ (x i).d)
    (l : ∀ i, (z i).Lifts) (lifts : Scan.Batch Γ (fun i => (z i).columns (l i)))
    (live : Ready Γ x (fun i => (z i).listed (hd i) (l i))) :
    Executes Γ x (fun i => (z i).listed (hd i) (l i)) := by
  have count : Num Γ (fun i => (l i).length) := lifts.count.congr (fun _ => List.length_map _)
  have pack : Word Γ (fun i => (z i).pack (l i)) := Word.append lifts data.raw
  apply alternatives (x := x) (fun i => (z i).trial (hd i)) l live count
  intro β Δ e inc j hj trial current
  let c := fun i => (z (e i)).inputs (l (e i)) (j i)
  have len : Num Δ (fun i => (c i).length) :=
    (data.arity.weaken inc).congr (fun i => ((z (e i)).inputs_length (l (e i)) (j i)).symm)
  apply conjunction (x := fun i => x (e i)) (fun i => hd (e i)) c current len
  intro γ Θ f ext u hu
  have hs := (data.size.weaken inc).weaken ext
  have hq := (data.arity.weaken inc).weaken ext
  have hp := (pack.weaken inc).weaken ext
  exact (First.Listed.Pack.read_word hs hq hp (hj.weaken ext) hu).congr
    (fun i => (z (e (f i))).operand (l (e (f i))) (j (f i)) (u i))

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ} {r : Rates} {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

variable {α : Type} {Γ : Context α} {x : α → Session} {z : ∀ i, Focus (x i)}

theorem EnumerationSelected.enumerated (data : EnumerationSelected Γ x z) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k) (h : ∀ i, ¬ (z i).q ≤ (x i).d)
    (l : ∀ i, (z i).Lifts) (e : ∀ i, (z i).scan k = some (l i))
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  let h₁ := fun i => (by decide : 1 ≤ 5).trans (hd i)
  have eq := fun i => (z i).listed_eq (hd i) (U i) (h i) (l i) (e i)
  have port := live.restrict (fun i => (x i).used ((z i).listed (h₁ i) (l i))) (by
    intro i w hw
    dsimp only
    rw [eq i]
    exact hw)
  have call := data.listed h₁ l (data.lifts hd k l e) port
  apply Plays.congr call
  · intro i
    dsimp only
    rw [eq i]
    rfl
  · intro i
    dsimp only
    rw [eq i]
    rfl

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers

variable {k : ℕ} {r : Rates} {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

def EnumerationResidualRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    ∀ z : ∀ i, Focus (x i), EnumerationSelected Γ x z →
    ∀ (h : ∀ i, ¬ (z i).q ≤ (x i).d) (e : ∀ i, (z i).scan k = none),
    let p := fun i => (z i).remaining (U i) (h i) (e i)
    Ready Γ x p → Executes Γ x p

namespace EnumerationResidualRuns

variable (run : EnumerationResidualRuns M)

include run

theorem large {α : Type} {Γ : Context α} {x : α → Session}
    (hd : ∀ i, 5 ≤ (x i).d) (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (rate : ∀ i, (x i).r = r) (actual : ∀ i, HEq (U i) (M (x i).d (hd i)))
    (z : ∀ i, Focus (x i)) (data : EnumerationSelected Γ x z) (h : ∀ i, ¬ (z i).q ≤ (x i).d)
    (live : Ready Γ x (fun i => (z i).job (hd i) (U i))) :
    Executes Γ x (fun i => (z i).job (hd i) (U i)) := by
  apply Plays.option (z := fun i => (z i).scan k) (data.overflow hd k)
  · intro β f e
    let p := fun i => (z (f i)).remaining (U (f i)) (h (f i)) (e i)
    have eq := fun i => (z (f i)).overflow_requests (hd (f i)) (U (f i)) (h (f i)) (e i)
    have child := (live.reindex f).restrict (fun i => (x (f i)).used (p i)) (by
      intro i w hw
      dsimp only [Session.used]
      rw [eq i]
      exact hw)
    have sent := run (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (fun i => z (f i))
      (data.reindex f) (fun i => h (f i)) e child
    have answer := Plays.finish sent (v := fun i => (x (f i)).reply
      (shrink (x (f i)).R ((p i).run (x (f i)).f))) (by
        intro γ g out
        exact shrinkWord (fun i => (x (f (g i))).R)
          (fun i => (p (g i)).run (x (f (g i))).f) (child.degree.reindex g) out)
    exact Plays.congr answer (fun i => congrArg (List.flatMap (x (f i)).script) (eq i).symm)
      (fun i => ((z (f i)).overflow_value (hd (f i)) (U (f i)) (h (f i)) (e i)).symm)
  intro β f l e
  exact (data.reindex f).enumerated (fun i => hd (f i)) (fun i => U (f i))
    (fun i => h (f i)) l e (live.reindex f)

theorem cells : EnumerationCellRuns M := by
  intro α Γ x hd U rate actual data b word h j l hj hl p live
  let z : ∀ i, Focus (x i) := fun i => ⟨b i,h i,j i,l i⟩
  have info : EnumerationSelected Γ x z := ⟨data,word,hj,hl⟩
  apply Plays.ifTest (Fold.isLess data.degree info.arity)
  · intro β f long
    exact large run (fun i => hd (f i)) (fun i => U (f i)) (fun i => rate (f i))
      (fun i => actual (f i)) (fun i => z (f i)) (info.reindex f)
      (fun i => Nat.not_le_of_lt (long i)) (live.reindex f)
  intro β f small
  exact (info.reindex f).short (fun i => hd (f i)) (fun i => U (f i))
    (fun i => Nat.le_of_not_gt (small i)) (live.reindex f)

theorem computes (good : ∀ d hd, (M d hd).Correct) (priced : ∀ d hd, (M d hd).Priced) :
    EnumerationComputes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) :=
  EnumerationCellRuns.computes (cells run) good priced

end EnumerationResidualRuns

theorem enumerationMatching {a : ℕ} (r : Rates)
    (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)
    (run : EnumerationResidualRuns (fun d hd => Fixed.Prefix.service r hd (aut d hd))) :
    EnumerationComputes (fun d hd => Ordinary.Matching.tables r hd (aut d hd)) :=
  EnumerationResidualRuns.computes run (fun d hd => Fixed.Prefix.service_correct r hd (aut d hd))
    (fun d hd => Fixed.Prefix.service_priced r hd (aut d hd))

end GI.Quartic.TableRAM

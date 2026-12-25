module

public import Isomorphism.First.Enumeration.Table.Computes
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Cells

@[expose] public section

/-!
# Traversal of the numbered hierarchy

At entry, compute the request scale once by capped powering. Every
row uses this value with the same degree. The initial row count
bounds the fold.
At a stage it computes each pair in the original order, then installs the
entire resulting matrix together with its induced action.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Context α} {x : α → Session} {k : ℕ} {r : Rates}

structure EnumerationHeader (Γ : Context α) (x : α → Session) : Prop where
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => GI.Enumeration.requestScale (x i).d)
  input : Word Γ (fun i => (x i).input)

theorem EnumerationHeader.weaken (h : EnumerationHeader Γ x) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : EnumerationHeader Δ (fun i => x (e i)) :=
  ⟨h.degree.pull e inc.port inc.value,h.scale.pull e inc.port inc.value,
    h.input.pull e inc.port inc.value⟩

theorem EnumerationHeader.reindex (h : EnumerationHeader Γ x) (e : β → α) :
    EnumerationHeader (Γ.reindex e) (fun i => x (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

variable (M : ∀ d, 5 ≤ d → PrimitiveService r d k)

/-- The formula to run one transitive table receives its current
packet. The port is restricted to the log of this particular row. -/
def EnumerationTransitiveRuns : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    EnumerationHeader Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    Ready Γ x (fun i => (b i).solve (hd i) (U i)) →
    Executes Γ x (fun i => (b i).solve (hd i) (U i))

theorem enumerationReductionAt {work : ℕ → ℕ} {b : ℕ}
    (bound : ∀ d, 5 ≤ d → GI.Enumeration.requestScale d ≤ work d ^ b)
    (price : ∀ d hd, (M d hd).Priced) (row : EnumerationTransitiveRuns M) :
    EnumerationComputes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) work where
  priced d hd := (M d hd).reduction_priced _ (price d hd)
  execute := by
    intro α Γ x U hd rate actual degree scale input valid port
    let h := fun i => (by decide : 1 ≤ 5).trans (hd i)
    let y := fun i => (x i).inner (rate i)
    let m := fun i => M (x i).d (hd i)
    obtain ⟨base,hn⟩ := read (x := x) input
    have top : Ready Γ x (fun i => (U i).expand (x i).R (x i).t) :=
      ⟨base,port,valid⟩
    have request := First.Cap.capped (First.Cap.fixed_power scale b) (First.Cap.square degree)
    have data : EnumerationHeader Γ y :=
      ⟨degree,request.congr (fun i => min_eq_right (bound _ (hd i))),input⟩
    apply Executes.outside rate h m U actual
    apply combine (x := y) h (fun i => (m i).orbitCalls (h i) (x i).R (x i).t)
      hn (Ready.inside rate h m U actual top)
    intro β Δ e inc j pos ready
    have info := data.weaken inc
    exact row (fun i => y (e i)) (fun i => hd (e i)) (fun i => m (e i))
      (fun _ => rfl) (fun _ => HEq.rfl) info
      (fun i => (y (e i)).initial (j i)) (initialWord j info.input pos) ready

theorem enumerationReduction (price : ∀ d hd, (M d hd).Priced) (row : EnumerationTransitiveRuns M) :
    EnumerationComputes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) :=
  enumerationReductionAt M (b := 1)
    (fun _ hd => by rw [pow_one]; exact GI.Enumeration.request_le_work hd) price row

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (packet)

variable {α : Type} {Γ : Context α} {k : ℕ} {r : Rates}
  {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

/-- A single nonterminal stage. The answer is serialized as the
whole parent matrix with the induced columns of the input generators. -/
def EnumerationStageRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    EnumerationHeader Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    ∀ h : ∀ i, 2 ≤ (b i).n,
    let p := fun i => (b i).stage (hd i) (U i) (h i)
    Available Γ x (fun i => (x i).used (p i)) →
    Plays Γ (fun i => (x i).visible (p i)) (fun i =>
      (packet (x i).R ((b i).upper (h i)) ((p i).run (x i).f)).encode)

theorem EnumerationStageRuns.tick (stage : EnumerationStageRuns M)
    (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k)
    (rate : ∀ i, (x i).r = r) (actual : ∀ i, HEq (U i) (M (x i).d (hd i)))
    (data : EnumerationHeader Γ x) (t : ∀ i, Session.Progress (hd i) (U i))
    (word : Word Γ (fun i => (t i).board.word))
    (live : Ready Γ x (fun i => (t i).rest)) :
    Plays Γ (fun i => (t i).events) (fun i => (t i).next.board.word) := by
  have hn := Session.Board.rows (b := fun i => (t i).board) word
  apply Plays.cases (Fold.isLess (Num.const Γ 1) hn)
  · let f := @Subtype.val α (fun i => 1 < (t i).board.n)
    let h : ∀ i : {i // 1 < (t i).board.n}, 2 ≤ (t (f i)).board.n := fun i => i.property
    have offered := (live.reindex f).restrict (fun i => (x (f i)).used ((t (f i)).part (h i)))
      (fun i => (t (f i)).inside (h i))
    have run := stage (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (data.reindex f)
      (fun i => (t (f i)).board) (word.reindex f) h offered
    apply Plays.congr run
    · intro i
      rw [Session.Progress.events,dite_eq_left (h i)]
    · intro i
      rw [Session.Progress.next,dite_eq_left (h i)]
      rfl
  · let f := @Subtype.val α (fun i => ¬ 1 < (t i).board.n)
    apply Plays.congr (Plays.done (word.reindex f))
    · intro i
      rw [Session.Progress.events,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
    · intro i
      rw [Session.Progress.next,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
      rfl

private theorem enumeration_correct_of_heq {d : ℕ} (r s : Rates)
    (a : PrimitiveService r d k) (b : PrimitiveService s d k)
    (e : r = s) (same : HEq a b) (h : b.Correct) : a.Correct := by
  subst s
  exact (eq_of_heq same).symm ▸ h

theorem EnumerationStageRuns.transitive (stage : EnumerationStageRuns M) (correct : ∀ d hd, (M d hd).Correct) :
    EnumerationTransitiveRuns M := by
  intro α Γ x hd U rate actual data b word live
  let t : ∀ i, Session.Progress (hd i) (U i) := fun i =>
    ⟨b i,enumeration_correct_of_heq _ _ _ _ (rate i) (actual i) (correct _ _), live.good i⟩
  let u := fun i j => ((t i).state j).board.word
  let p := fun i (j : Fin (b i).n) => (t i).script j.val
  have turn : Fold.Turn Γ (fun i => (b i).n) p u := by
    intro β Δ e inc j _ seen
    let step := fun i => (t (e i)).state (j i).val
    have current := (live.weaken inc).restrict (fun i => (x (e i)).used (step i).rest)
      (fun i => (t (e i)).included (j i).val)
    exact stage.tick (fun i => x (e i)) (fun i => hd (e i)) (fun i => U (e i))
      (fun i => rate (e i)) (fun i => actual (e i)) (data.weaken inc) step seen current
  have cap := Cap.fixed_power ((Num.const Γ 16).add data.input.length) 14
  have run := Plays.fold (p := p) (u := u) word (Session.Board.rows (b := b) word)
    turn cap (fun i j _ => ((t i).state j).board.length)
  have done := Plays.congr run (r := fun i => (x i).visible (t i).rest)
    (v := fun i => (t i).terminal.word) (fun i => (t i).full) (fun _ => rfl)
  apply Plays.finish done
  intro β e endWord
  let a := fun i => (t (e i)).zero
  exact (Session.Board.value (b := fun i => (t (e i)).terminal) endWord a a
    (Num.const _ 0) (Num.const _ 0)).congr (fun i => (t (e i)).finalCell.symm)

end GI.Quartic.TableRAM

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Tables GI.Faithful
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Graph.FirstPlans.Frame.Layers (header packet columns)

variable {α : Type} {Γ : Context α} {k : ℕ} {r : Rates}
  {M : ∀ d, 5 ≤ d → PrimitiveService r d k}

def EnumerationCellRuns (M : ∀ d, 5 ≤ d → PrimitiveService r d k) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    EnumerationHeader Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    ∀ h : ∀ i, 2 ≤ (b i).n, ∀ j l : ∀ i, Fin ((b i).arity (h i)),
    Num Γ (fun i => (j i).val) → Num Γ (fun i => (l i).val) →
    let p := fun i => (b i).task (hd i) (U i) (h i) (j i) (l i)
    Ready Γ x p → Executes Γ x p

theorem EnumerationCellRuns.stage (run : EnumerationCellRuns M) : EnumerationStageRuns M := by
  intro α Γ x hd U rate actual data b input h p live
  let q := fun i => (b i).task (hd i) (U i) (h i)
  let l := fun i j z => (x i).visible (q i j z)
  let u := fun i j z => (x i).result (q i j z)
  have cell : Batch.Pairs Γ l u := by
    intro β Δ f addr he j z hj hz
    let inc : Inclusion Γ Δ f := ⟨addr,he⟩
    have port := (live.weaken inc).restrict (fun i => (x (f i)).used (q (f i) (j i) (z i)))
      (fun i => (b (f i)).inside _ _ _ _ _)
    exact run (fun i => x (f i)) (fun i => hd (f i)) (fun i => U (f i))
      (fun i => rate (f i)) (fun i => actual (f i)) (data.weaken inc)
      (fun i => b (f i)) (input.pull f addr he) (fun i => h (f i)) j z hj hz port
  have m := Session.Board.count h input
  have col := Session.Board.induced h input
  have raw := Plays.square m cell
  apply Plays.congr (u := fun i => header (x i).R ((b i).upper (h i)) ++
    Batch.packed (fun j => Batch.packed (u i j)))
    (Plays.finish raw (fun f grid => (col.reindex f).append grid))
  · exact fun i => (b i).scripts _ _ _
  · exact fun i => (b i).encoded _ _ _

theorem EnumerationCellRuns.computes (run : EnumerationCellRuns M)
    (correct : ∀ d hd, (M d hd).Correct) (price : ∀ d hd, (M d hd).Priced) :
    EnumerationComputes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) :=
  enumerationReduction M price (EnumerationStageRuns.transitive (EnumerationCellRuns.stage run) correct)

end GI.Quartic.TableRAM

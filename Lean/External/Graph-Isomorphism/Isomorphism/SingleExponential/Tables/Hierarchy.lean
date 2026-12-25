module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Solver

@[expose] public section

/-!
# Tables at the visible request scale

The graph uses a numbered presentation at degree d, and a projected
call uses one at degree d+s. The actual label k is visible as a unary
number. Only the request scale at d is needed for the search cutoffs.
Both clients use the same traversal of the marked simple sections.
-/

noncomputable section

namespace GI.Quartic.TableRAM.SingleExponential

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

section

abbrev rates (_d : ℕ) := Row.Enumeration.internalRates (Row.seed 0) Row.Enumeration.familyExponent

structure Instance where
  d : ℕ
  s : ℕ
  main : GI.CFSG.Factors
  hd : 5 ≤ d
  G : Type
  L : Type
  [group : Group G]
  [image : Group L]
  k : ℕ
  hk : d ≤ k
  R : Numbered k s G
  t : Tables.Input G
  μ : G →* L
  hg : GammaHat d L
  hv : Visible μ t
  f : ∀ q : (rates d).Request R t, q.val.Reply
  script : (rates d).Request R t → Script

attribute [instance] Instance.group Instance.image

namespace Instance

variable (x : Instance)

abbrev session : Session where
  d := x.k
  s := x.s
  G := x.G
  R := x.R
  t := x.t
  r := rates x.d
  f := x.f
  script := x.script

abbrev plan : x.session.Plan :=
  Row.Enumeration.program (Row.Enumeration.service (Row.seed 0) x.hd x.main.aut) x.R x.t x.hd
    x.hk x.hg x.hv

end Instance

def Computes : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Instance),
    Num Γ (fun i => (x i).d) → Num Γ (fun i => (x i).k) →
    Num Γ (fun i => (Scales.mk (x i).d).P) →
    Word Γ (fun i => (x i).session.input) →
    (∀ i, (x i).session.valid (x i).plan) →
    Handles Γ (fun i => (x i).session) (fun i => (x i).session.used (x i).plan) →
    Executes Γ (fun i => (x i).session) (fun i => (x i).plan)

end

/-!
## The hierarchy with two independent degree parameters

Each state uses the caller's presentation at degree k. The kernel
of the visible action is carried as a proof through the successive
quotient actions. The service and thresholds keep the original `d`.
-/

section

namespace Instance

variable (x : Instance)

abbrev pos : 1 ≤ x.k := (by decide : 1 ≤ 5).trans (x.hd.trans x.hk)
abbrev service := Row.Enumeration.service (a := Row.Enumeration.familyExponent) (Row.seed 0) x.hd x.main.aut
abbrev calls := Row.Enumeration.orbitCalls x.service x.R x.t x.hd x.hk x.hg x.hv

variable (b : x.session.Board) (hf : x.μ.ker ≤ b.action.toPerm.ker)

abbrev solve : x.session.Plan :=
  Row.Enumeration.hierarchy x.service x.R x.t x.hd x.hk x.hg
    (Hierarchy.build x.R.gens x.R.generated b.action b.positive b.transitive) b.bounded hf b.cell

variable (h : 2 ≤ b.n)

abbrev task (i j : Fin (b.arity h)) : x.session.Plan :=
  Row.Enumeration.pair x.service x.R x.t x.hd x.hk x.hg (b.parent h)
    b.bounded hf b.cell i (b.primitive h i) j

abbrev stage := Fixed.matrix (x.task b hf h)

abbrev above :=
  Row.Enumeration.hierarchy x.service x.R x.t x.hd x.hk x.hg
    (Hierarchy.build x.R.gens x.R.generated (b.upper h) (b.top h) (b.orbit h))
    ((b.parent h).parent_count.trans b.bounded) (Row.parent_fixed (b.parent h) hf)

theorem step : x.solve b hf = (x.stage b hf h).bind (x.above b hf h) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change 2 ≤ n at h
  match n with
  | 0 => omega
  | 1 => omega
  | n+2 =>
    unfold solve
    rw [Hierarchy.build,Row.Enumeration.hierarchy]

theorem last (e : ¬ 2 ≤ b.n) :
    x.solve b hf = .charge (x.t.measure x.R ^ (rates x.d).operation)
      (.done (b.cell ⟨0,b.positive⟩ ⟨0,b.positive⟩)) := by
  rcases b with ⟨n,ρ,c,hn,bound,ht,hc,hs⟩
  change ¬ 2 ≤ n at e
  obtain rfl : n = 1 := by omega
  unfold solve
  rw [Hierarchy.build,Row.Enumeration.hierarchy]
  rfl

end Instance

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}

structure Data (Γ : Context α) (x : α → Instance) : Prop where
  degree : Num Γ (fun i => (x i).d)
  label : Num Γ (fun i => (x i).k)
  scale : Num Γ (fun i => (Scales.mk (x i).d).P)
  input : Word Γ (fun i => (x i).session.input)

theorem Data.weaken (h : Data Γ x) {e : β → α} (inc : Inclusion Γ Δ e) :
    Data Δ (fun i => x (e i)) :=
  ⟨h.degree.weaken inc,h.label.weaken inc,h.scale.weaken inc,h.input.weaken inc⟩

theorem Data.reindex (h : Data Γ x) (e : β → α) :
    Data (Γ.reindex e) (fun i => x (e i)) :=
  h.weaken ⟨id,fun _ _ => rfl⟩

end

/-!
## One complete level through the visible quotient

Validity splits into validity of the matrix and its continuation.
The returned matrix has the required compatible fibers, and the
same invisible subgroup fixes the parent action.
-/

section

structure Progress (x : Instance) where
  board : x.session.Board
  fixed : x.μ.ker ≤ board.action.toPerm.ker
  valid : x.session.valid (x.solve board fixed)

namespace Progress

variable {x : Instance} (t : Progress x) (h : 2 ≤ t.board.n)

abbrev rest := x.solve t.board t.fixed
abbrev part := x.stage t.board t.fixed h
abbrev grid := (t.part h).run x.f
abbrev future := x.above t.board t.fixed h (t.grid h)

theorem requests :
    t.rest.requests x.f = (t.part h).requests x.f ++ (t.future h).requests x.f := by
  rw [rest,x.step t.board t.fixed h,Query.requests_bind]

theorem inside (w : x.session.Request) (hw : x.session.used (t.part h) w) : x.session.used t.rest w := by
  rw [Session.used,t.requests h]
  exact List.mem_append_left _ hw

theorem good : x.session.valid (t.part h) :=
  fun w hw => t.valid w (t.inside h w hw)

theorem after : x.session.valid (t.future h) := by
  intro w hw
  apply t.valid
  change x.session.used t.rest w
  rw [Session.used,t.requests h]
  exact List.mem_append_right _ hw

def rise : Progress x where
  board := {
    n := t.board.arity h
    action := t.board.upper h
    cell := t.grid h
    positive := t.board.top h
    bounded := (t.board.parent h).parent_count.trans t.board.bounded
    transitive := t.board.orbit h
    compatible := by
      have exactGrid := Fixed.matrix_exact (x.task t.board t.fixed h) x.f
        ((t.board.parent h).table (entries t.board.cell))
        (fun i j => Row.Enumeration.pair_exact x.service x.R x.t x.hd x.hk x.hg (t.board.parent h)
          t.board.bounded t.fixed t.board.cell i (t.board.primitive h i)
          x.f j t.board.compatible) (t.good h)
      exact exactGrid.symm ▸ (t.board.parent h).compatible t.board.compatible
    small := Fixed.matrix_compact _ x.f fun i j =>
      Row.Enumeration.pair_compact x.service x.R x.t x.hd x.hk x.hg (t.board.parent h)
        t.board.bounded t.fixed t.board.cell i (t.board.primitive h i) x.f j
  }
  fixed := Row.parent_fixed (t.board.parent h) t.fixed
  valid := t.after h

theorem decrease : (t.rise h).board.n < t.board.n :=
  Least.decrease _ _ h

theorem returned : x.session.result t.rest = x.session.result (t.rise h).rest := by
  change x.session.result t.rest = x.session.result (t.future h)
  rw [Session.result,rest,x.step t.board t.fixed h,Query.run_bind]

def next := if h : 2 ≤ t.board.n then t.rise h else t

def events : Script :=
  if h : 2 ≤ t.board.n then x.session.visible (t.part h) else []

theorem log : x.session.visible t.rest = t.events ++ x.session.visible t.next.rest := by
  by_cases p : 2 ≤ t.board.n
  · rw [events,next,dite_eq_left p,dite_eq_left p,Session.visible,t.requests p,List.flatMap_append]
    rfl
  · rw [events,next,dite_eq_right p,dite_eq_right p,List.nil_append]

theorem value : x.session.result t.rest = x.session.result t.next.rest := by
  unfold next
  split
  · exact t.returned _
  · rfl

theorem subset (w : x.session.Request) (hw : x.session.used t.next.rest w) : x.session.used t.rest w := by
  unfold next at hw
  split at hw
  · rename_i p
    rw [Session.used,t.requests p]
    exact List.mem_append_right _ hw
  · exact hw

end Progress

end

/-!
## The exact hierarchy script in the covering presentation

Every nonsingleton turn strictly decreases the size. Singleton
turns copy the final state without issuing any further requests.
-/

section

namespace Progress

variable {x : Instance} (t : Progress x)

def state : ℕ → Progress x
  | 0 => t
  | j+1 => (state j).next

theorem included (j : ℕ) (w : x.session.Request) (hw : x.session.used (t.state j).rest w) : x.session.used t.rest w := by
  induction j with
  | zero => exact hw
  | succ j ih => exact ih ((t.state j).subset w hw)

theorem height (j : ℕ) : (t.state j).board.n + j ≤ t.board.n ∨ (t.state j).board.n = 1 := by
  induction j with
  | zero => exact .inl le_rfl
  | succ j ih =>
    let u := t.state j
    change u.next.board.n + (j+1) ≤ t.board.n ∨ u.next.board.n = 1
    by_cases h : 2 ≤ u.board.n
    · rw [next,dite_eq_left h]
      have lower := u.decrease h
      change u.board.n + j ≤ t.board.n ∨ u.board.n = 1 at ih
      omega
    · rw [next,dite_eq_right h]
      exact .inr (by have := u.board.positive; omega)

abbrev endState := t.state t.board.n
abbrev terminal := t.endState.board

theorem endHeight : ¬ 2 ≤ t.terminal.n := by
  have h := t.height t.board.n
  change ¬ 2 ≤ (t.state t.board.n).board.n
  omega

abbrev zero : Fin t.terminal.n := ⟨0,t.terminal.positive⟩

theorem finalCell :
    x.session.result t.rest = x.session.reply (t.terminal.cell t.zero t.zero) := by
  have eq (j : ℕ) : x.session.result t.rest = x.session.result (t.state j).rest := by
    induction j with
    | zero => rfl
    | succ j ih => exact ih.trans (t.state j).value
  refine (eq t.board.n).trans ?_
  change x.session.result (x.solve t.terminal t.endState.fixed) = _
  rw [x.last t.terminal t.endState.fixed t.endHeight]
  rfl

abbrev script (j : ℕ) := (t.state j).events

theorem history (n : ℕ) :
    x.session.visible t.rest = (List.range n).flatMap t.script ++ x.session.visible (t.state n).rest := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [ih,(t.state j).log,List.range_succ,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.append_assoc]
    rfl

theorem full :
    (List.finRange t.board.n).flatMap (fun j => t.script j.val) = x.session.visible t.rest := by
  have eq : (List.finRange t.board.n).map Fin.val = List.range t.board.n := by
    apply List.ext_getElem <;> simp
  have empty : x.session.visible t.endState.rest = [] := by
    change x.session.visible (x.solve t.terminal t.endState.fixed) = []
    rw [x.last t.terminal t.endState.fixed t.endHeight]
    rfl
  rw [t.history t.board.n,empty,List.append_nil,←eq,List.flatMap_map]

end Progress

end

/-!
## Running one hierarchy from a sequence of matrix executions

The bound is the original orbit size. Each turn stores at most one
current packet. Only its active case enters the matrix procedure.
-/

section

open GI.RAM.First
open GI.Graph.FirstPlans.Frame.Layers (packet)

def Stages : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Instance), Data Γ x →
    ∀ t : ∀ i, Progress (x i), Word Γ (fun i => (t i).board.word) →
    ∀ h : ∀ i, 2 ≤ (t i).board.n,
    let p := fun i => (t i).part (h i)
    Available Γ (fun i => (x i).session) (fun i => (x i).session.used (p i)) →
    Plays Γ (fun i => (x i).session.visible (p i)) (fun i =>
      (packet (x i).R ((t i).board.upper (h i)) ((p i).run (x i).f)).encode)

namespace Stages

variable {α : Type} {Γ : Context α} (stage : Stages)
    (x : α → Instance) (data : Data Γ x) (t : ∀ i, Progress (x i))
    (word : Word Γ (fun i => (t i).board.word))
    (live : Ready Γ (fun i => (x i).session) (fun i => (t i).rest))
include stage data word live

theorem tick :
    Plays Γ (fun i => (t i).events) (fun i => (t i).next.board.word) := by
  have hn := Session.Board.rows (b := fun i => (t i).board) word
  apply Plays.cases (Fold.isLess (Num.const Γ 1) hn)
  · let f := @Subtype.val α (fun i => 1 < (t i).board.n)
    let h : ∀ i : {i // 1 < (t i).board.n}, 2 ≤ (t (f i)).board.n := fun i => i.property
    have offered := (live.reindex f).restrict (fun i => (x (f i)).session.used ((t (f i)).part (h i)))
      (fun i => (t (f i)).inside (h i))
    have run := stage (fun i => x (f i)) (data.reindex f) (fun i => t (f i))
      (word.reindex f) h offered
    apply Plays.congr run
    · intro i
      rw [Progress.events,dite_eq_left (h i)]
    · intro i
      rw [Progress.next,dite_eq_left (h i)]
      rfl
  · let f := @Subtype.val α (fun i => ¬ 1 < (t i).board.n)
    apply Plays.congr (Plays.done (word.reindex f))
    · intro i
      rw [Progress.events,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
    · intro i
      rw [Progress.next,dite_eq_right (show ¬ 2 ≤ (t i.val).board.n from i.property)]
      rfl

theorem transitive :
    Executes Γ (fun i => (x i).session) (fun i => (t i).rest) := by
  let u := fun i j => ((t i).state j).board.word
  let p := fun i (j : Fin (t i).board.n) => (t i).script j.val
  have turn : Fold.Turn Γ (fun i => (t i).board.n) p u := by
    intro β Δ e inc j _ seen
    let step := fun i => (t (e i)).state (j i).val
    have current := (live.weaken inc).restrict (fun i => (x (e i)).session.used (step i).rest)
      (fun i => (t (e i)).included (j i).val)
    exact stage.tick (fun i => x (e i)) (data.weaken inc) step seen current
  have cap := Cap.fixed_power ((Num.const Γ 16).add data.input.length) 14
  have run := Plays.fold (p := p) (u := u) word (Session.Board.rows (b := fun i => (t i).board) word)
    turn cap (fun i j _ => ((t i).state j).board.length)
  have done := Plays.congr run (r := fun i => (x i).session.visible (t i).rest)
    (v := fun i => (t i).terminal.word) (fun i => (t i).full) (fun _ => rfl)
  apply Plays.finish done
  intro β e endWord
  let a := fun i => (t (e i)).zero
  exact (Session.Board.value (b := fun i => (t (e i)).terminal) endWord a a
    (Num.const _ 0) (Num.const _ 0)).congr (fun i => (t (e i)).finalCell.symm)

end Stages

end

/-!
## Sweeping all orbits with the caller's original presentation

Restriction uses the visible numbered columns. The proof that the
invisible subgroup fixes the current orbit is supplied from the initial
action. The final intersections remain on the original faithful set.
-/

section

namespace Instance

variable (x : Instance) (j : Fin x.t.rows)

abbrev fixed : x.μ.ker ≤ (x.session.initial j).action.toPerm.ker :=
  Row.orbit_fixed x.R x.t x.hv j

def start (h : x.session.valid (x.calls j)) : Progress x :=
  ⟨x.session.initial j,x.fixed j,h⟩

end Instance

theorem Stages.computes (h : Stages) : Computes := by
  intro α Γ x degree label scale input valid port
  let y := fun i => (x i).session
  obtain ⟨base,hn⟩ := read (x := y) input
  have data : Data Γ x := ⟨degree,label,scale,input⟩
  have top : Ready Γ y (fun i => (x i).plan) := ⟨base,port,valid⟩
  apply combine (x := y) (fun i => (x i).pos) (fun i => (x i).calls) hn top
  intro β Δ e inc j pos live
  have info := data.weaken inc
  let t := fun i => (x (e i)).start (j i) (live.good i)
  have word := initialWord (x := fun i => y (e i)) j info.input pos
  exact h.transitive (fun i => x (e i)) info t word live

end

end GI.Quartic.TableRAM.SingleExponential

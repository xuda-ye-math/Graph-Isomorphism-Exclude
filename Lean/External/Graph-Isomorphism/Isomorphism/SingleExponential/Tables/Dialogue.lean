module

public import Isomorphism.SingleExponential.Tables.Raw
public import Isomorphism.SingleExponential.Tables.Prices
public import Isomorphism.SingleExponential.Tables.Replay
public import Isomorphism.SingleExponential.Tables.Installation
public import Isomorphism.First.Caller.Orbit.Finish

@[expose] public section

/-!
# The graph dialogue at the request scale

A graph query has one physical request and one physical reply per
logical call. No answer appears before the corresponding request.
The final projection keeps the order of the successful generators,
including multiplicities. Failure supplies the empty generator list.
-/

noncomputable section

namespace GI.SingleExponential.Table

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.Tables
open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Resolve
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.TableRAM

structure Execution where
  d : ℕ
  hd : 5 ≤ d
  w : Graph.Payload
  h : GammaHat d w.baseGroup
  hf : w.FaithfulFirst
  f : w.FirstReplies h hf rates
  good : ∀ q : w.FirstTask h hf rates, q.val.Good w.p (f q)

namespace Execution

variable (x : Execution) (main : GI.CFSG.Factors)

abbrev R := x.w.firstBase x.h x.hf
abbrev t := x.w.firstTable x.h x.hf
abbrev input := (x.t.packet x.R).encode
abbrev Request := x.w.FirstTask x.h x.hf rates
abbrev question (q : x.Request) := raw x.w x.h x.hf q
abbrev reply (q : x.Request) := response x.w x.h x.hf q (x.f q)
abbrev size (q : x.Request) := volume x.w x.h x.hf q
abbrev label (q : x.Request) := (x.question q,x.reply q)

abbrev task := (reduction main x.d x.hd).expand x.R x.t
abbrev path := (x.task main).requests x.f
abbrev result := (x.task main).run x.f
abbrev answer := Orbits.output x.w (x.result main)

abbrev session : GI.Quartic.TableRAM.SingleExponential.Instance where
  d := x.d
  s := x.w.p
  main := main
  hd := x.hd
  G := x.w.baseGroup
  L := x.w.baseGroup
  k := x.d
  hk := le_rfl
  R := x.R
  t := x.t
  μ := MonoidHom.id _
  hg := x.h
  hv := identity_visible x.t
  f := x.f
  script q := [x.label q]

abbrev dialogue := (x.session main).session

theorem visible :
    (x.dialogue main).visible (x.session main).plan = (x.path main).map x.label := by
  change (x.path main).flatMap (fun q => [x.label q]) = _
  generalize x.path main = qs
  induction qs with
  | nil => rfl
  | cons q qs ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

def source : Source where
  d := x.d
  hd := x.hd
  v := x.input
  answer := x.answer main
  log := (x.path main).map x.label

variable {main} {α : Type} {Γ : Context α}

theorem gives (x : α → Execution) (main : GI.CFSG.Factors) :
    Handles Γ (fun i => (x i).dialogue main)
      (fun i => ((x i).dialogue main).used ((x i).session main).plan) := by
  intro β Δ e addr he q active word
  have send := merged_raw (fun i => (x (e i)).R) (fun i => (q i).val) word
  exact Plays.ask send (fun i => (x (e i)).reply (q i))

theorem finishing (x : α → Execution) (main : GI.CFSG.Factors)
    (size : Num Γ (fun i => (x i).w.p))
    (out : Word Γ (fun i => Pullback.reply (x i).R.action ((x i).result main))) :
    Word Γ (fun i => (x i).answer main) := by
  let u := fun i => (x i).R.action
  let z := fun i => (x i).result main
  have body := Pullback.content u z size out
  have gens := (Pullback.parts u (fun i => (z i).getD ⟨[],1⟩) size body).1
  apply Word.congr gens
  intro i
  rw [answer,Orbits.output_eq _ (x i).h (x i).hf]
  dsimp only [u,z,R]
  cases (x i).result main <;> rfl

theorem plays (x : α → Execution) (main : GI.CFSG.Factors)
    (degree : Num Γ (fun i => (x i).d))
    (scale : Num Γ (fun i => requestScale (x i).d))
    (input : Word Γ (fun i => (x i).input)) :
    Plays Γ (fun i => ((x i).source main).log) (fun i => ((x i).source main).answer) := by
  have size := (read (x := fun i => (x i).dialogue main) input).1.degree
  have run := GI.Quartic.TableRAM.SingleExponential.computes
    (fun i => (x i).session main) degree degree scale input
    (fun i q _ => (x i).good q) (gives x main)
  have out := Plays.finish run (v := fun i => (x i).answer main)
    (fun e reply => finishing (fun i => x (e i)) main (size.reindex e) reply)
  exact out.congr (fun i => (x i).visible main) (fun _ => rfl)

def validSource (main : GI.CFSG.Factors) (z : Source) :=
  ∃ x : Execution, x.source main = z

theorem next (main : GI.CFSG.Factors) :
    Source.NextAt TableScale.request (validSource main) := by
  intro α Γ y pre rem valid split hd hp hw saved
  unfold validSource at valid
  choose x eq using valid
  have he : y = fun i => (x i).source main := funext fun i => (eq i).symm
  subst y
  exact (plays x main hd hp hw).next pre rem split saved

end Execution
end GI.SingleExponential.Table

module

public import Isomorphism.Enumeration.Upper.Capacity
public import GIMachine.First.Quartic.Radical.Ambient
public import Isomorphism.First.Quartic.LabelStack.Problem
public import GIMachine.First.Quartic.LabelScheme.Source
public import GIMachine.First.Quartic.LabelScheme.Result
public import Isomorphism.First.Quartic.LabelStack.Result

@[expose] public section

/-!
# Physical cost of a transitive call

Pass an extra framed copy of the ambient packet to the evaluator.
The cost is uniform in the row domain. Every recursive request keeps
its numerical input and output when the additional promise about the
auxiliary action is dropped.
-/

noncomputable section

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable (r : Rates)

def limit (N : ℕ) :=
  let b := Upper.cap N
  (b + b * b + 1 + capacity N) + (2 * b + 1 + Upper.inputCap (Layers.Enumeration.headerSpec r) N)

theorem limit_poly : Poly (limit r) := by
  have t := Upper.cap_poly
  exact (((t.add (t.mul t)).add (Poly.const 1)).add capacity_poly).add
    ((((Poly.const 2).mul t).add (Poly.const 1)).add (Upper.input_poly _))

namespace Call

variable {r} (v : Call r)

theorem controlled :
    v.B.N ≤ limit r v.j.N ∧ v.original.length ≤ limit r v.j.N ∧
    v.input.length ≤ limit r v.j.N ∧ v.paired.length ≤ limit r v.j.N := by
  have hi : v.input.length ≤ Upper.inputCap (Layers.Enumeration.headerSpec r) v.j.N :=
    Upper.input _ v.j v.τ v.c v.rows v.small
  have hb : v.original.length + 2 + v.j.d ≤ Upper.cap v.j.N := Upper.bits v.j
  have hp := Upper.degree v.j
  have hd : v.j.d ≤ Upper.cap v.j.N := by omega
  have hm := Nat.mul_le_mul hd (show v.j.w.p ≤ Upper.cap v.j.N by omega)
  have ha := allowance_le v.j
  have he : v.B.N = v.j.d + v.j.d * v.j.w.p + 1 + allowance v.j := rfl
  rw [he,paired,First.Labels.pair_length,limit]
  omega

private theorem weaken {I : Type} {P Q : I → State → State → Prop} {a : Block}
    {s t : State} {n : ℕ} {l : List I}
    (hp : ∀ i s t, P i s t → Q i s t)
    (h : LocalRun P a s t l n) : LocalRun Q a s t l n := by
  have hr := Primitive.relabel id hp h
  rwa [List.map_id] at hr

theorem relay {k : ℕ} {a : Block} {s t : State} {n : ℕ}
    (h : LocalRun (Active.port k v.B.W v.B.f) a s t v.log n) :
    LocalRun (v.j.port k) a s t v.log n := by
  refine weaken (I := v.B.Request) (Q := v.j.port k) ?_ h
  intro q u y hq
  exact ⟨hq.2.1,hq.2.2⟩

end Call

end GI.Enumeration.Table.Transitive

end

/-!
# Transitive block from the labelled machine

The caller uses a fixed amount of register space in addition to the
width required by the evaluator. It passes the original table while
leaving the saved alignment untouched.
-/

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.Formula GI.RAM.First.Sweep GI.Tables

variable {r : Rates}

def Evaluates (r : Rates) := Active.Run (Call.B (r := r)) Call.paired Call.output Call.log

private theorem cost (p q : ℕ → ℕ) (hp : Poly p) (hq : Poly q) (r : Rates) :
    ∃ A b : ℕ, ∀ N : ℕ, 0 < N →
      1 + p (limit r N) + q (limit r N) ≤ A * N ^ b := by
  obtain ⟨A,b,h⟩ := ((Poly.const 1).add (hp.comp (limit_poly r))).add (hq.comp (limit_poly r))
  refine ⟨A*2^b,b,fun N hn => ?_⟩
  rw [Nat.mul_assoc,← Nat.mul_pow]
  exact (h N).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

set_option maxHeartbeats 550000 in
theorem compiled (h : Evaluates r) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Enumeration.headerSpec r)) := by
  obtain ⟨width,h⟩ := h
  refine ⟨18 + width,fun deg k hk => ?_⟩
  obtain ⟨C,q,hq,run⟩ := h (deg + 18) k (by omega)
  obtain ⟨P,p,hp,pre⟩ := First.Quartic.Transitive.prepend_program deg
  obtain ⟨A,b,bound⟩ := cost p q hp hq r
  refine ⟨⟨.seq (.basic P) C,A,b,?_⟩⟩
  intro main d hd w hw hf g hg x hx z n τ hb c hn ht hm hc cmd s hs hs' _
  let j : Lower.Case r := ⟨main,d,hd,w,hw,hf,x,hx,g,hg⟩
  let v : Call r := ⟨j,n,τ,hb,c,hn,ht,hm,hc⟩
  obtain ⟨hN,ho,hi,hx'⟩ := v.controlled
  have first := pre v.original v.input (limit r j.N) ho hi s (fun i h => hs.1 i (.inr h)) hs'
  have last := v.relay (run v (limit r j.N) hN hx' s hs)
  exact (LocalRun.after first last).mono (bound j.N j.nonzero)

end GI.Enumeration.Table.Transitive

/-!
# Joining the listed plan and table interpreter

The initial compiler reads the common action and the two generator
names. The resulting plan is framed separately from the action header.
The interpreter receives the unchanged rectangular grid alongside it.
-/

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.RAM.First.Quartic GI.RAM.Formula GI.Tables

namespace Call

variable {r : Rates} (v : Call r)

def request := Codec.nat.put v.W ++
  First.Labels.pair (Restriction.shared v.R v.P) (Restriction.names v.R v.z)

def header := First.Labels.pair v.D.header (Codec.nat.put v.W ++ Restriction.shared v.R v.P)

def profile := LabelScheme.profile v.R v.plan

def envelope := Restriction.envelope v.R v.side v.side v.c v.header v.profile

end Call

variable (r : Rates)

def Profiles := First.Labels.Transform (Call.request (r := r)) Call.profile

def Interpreter := Active.Run (Call.B (r := r)) Call.envelope Call.output Call.log

variable {r}

theorem envelope (h : Profiles r) :
    First.Labels.Transform (fun v : Call r => v.withCount (allowance v.j)) Call.envelope := by
  intro α Γ e w
  unfold Call.withCount at w
  obtain ⟨ha,hw⟩ := First.Labels.readNat w
  have hv := Call.visible e hw
  have hW : Num Γ (fun i => (e i).W) :=
    First.Quartic.Transitive.budget_num r.operation hv.size hv.p hv.n hv.k ha
  have req : Word Γ (fun i => (e i).request) :=
    hW.put.append (First.Labels.writePair hv.shared hv.names)
  have head : Word Γ (fun i => (e i).header) :=
    First.Labels.writePair hv.domain (hW.put.append hv.shared)
  exact First.Labels.writePair head (First.Labels.writePair (h e req) hv.rect)

private theorem join {ι : Type} (B : ι → Active.Base) (x y z o : ι → Bits)
    (l : ∀ i, List (B i).Request)
    (run : Active.Run B x y (fun _ => [])) (prep : First.Labels.Transform y z)
    (solve : Active.Run B z o l) : Active.Run B x o l :=
  (run.before (z := z) prep).seq solve

theorem evaluates (hp : Profiles r) (hi : Interpreter r) : Evaluates r :=
  join (Call.B (r := r)) Call.paired (fun v => v.withCount (allowance v.j))
    Call.envelope Call.output Call.log (Call.power r) (envelope hp) hi

theorem single (hp : Profiles r) (hi : Interpreter r) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Enumeration.headerSpec r)) :=
  compiled (evaluates hp hi)

end GI.Enumeration.Table.Transitive

/-!
# The local interpreter executes exactly the requested dialogue

The transitive solver places two setup charges before the same labelled
scheme. Neither charge changes the answer or appends a request. The
identity extension of the presentation also preserves the scoped action.
-/

namespace GI.Enumeration.Table.Transitive.Call

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.RAM GI.Tables

variable {r : Rates} (v : Call r)

abbrev body := v.plan.run v.j.scope v.rate v.j.t v.hd v.side v.side v.c

theorem answer (a : Answer v.j.x.acting) : v.D.wire a = v.j.answer a := by
  simp only [D,Active.Domain.wire,Active.answer,B,Lower.Case.answer,AdjustedBlock.answer,
    Lower.Case.scope,Fixed.Power.scope,Fixed.Scope.base,Fixed.Scope.raw,Fixed.Power.presentation,
    Fixed.Power.extend]
  rfl

theorem output_eq : v.D.wire (v.body.run v.j.g) = v.output := by
  refine (v.answer (v.body.run v.j.g)).trans ?_
  simp only [output,command,Label.Orbit.transitive,Query.run,Label.Input.solve,body,
    plan,built,z,side]

theorem log_eq : v.body.requests v.j.g = v.log := by
  simp only [log,command,Label.Orbit.transitive,Query.requests,Label.Input.solve,body,
    plan,built,z,side]
  rfl

end GI.Enumeration.Table.Transitive.Call

/-!
# Instantiating the rectangular interpreter at the root scheme

A transitive row problem supplies the same list of representatives on
each side. The listed layer and the common allowance certify all fields
of the interpreter's public input.
-/

noncomputable section

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM GI.RAM.First.Quartic GI.Tables

namespace Call

variable {r : Rates} (v : Call r)

abbrev σ := (Layers.Enumeration.marks r v.j.hd v.j.x).parents.comap v.j.proj.project

def problem (hn : LabelScheme.Native v.P v.plan) : Problem where
  D := v.D
  W := v.W
  n := v.n
  m := v.m
  ρ := v.ρ
  σ := v.σ
  P := v.P
  M := v.τ.stabilizer v.start
  K := ⊤
  scheme := v.plan
  I := Fin v.k
  J := Fin v.k
  L := v.side
  B := v.side
  c := v.c
  a := v.n
  b := Label.allowance v.m v.U
  native := hn
  listed := v.listed
  bounded := v.bounded
  fits := v.fits
  ha := v.points
  hb := v.expansion
  hl := v.volume
  hr := v.volume
  small := v.small_grid

variable (hn : LabelScheme.Native v.P v.plan)

theorem problem_input : (v.problem hn).input = v.envelope := by
  simp only [problem,Problem.input,Problem.header,envelope,profile,header,D,R]
  rfl

theorem problem_output : (v.problem hn).output = v.output := by
  refine Eq.trans ?_ v.output_eq
  simp only [problem,Problem.output,Problem.task,body,D,B]
  rfl

theorem problem_log : (v.problem hn).log = v.log := by
  refine Eq.trans ?_ v.log_eq
  simp only [problem,Problem.log,Problem.task,body,D,B]
  rfl

end Call

theorem interpreter {r : Rates} (hn : ∀ v : Call r, LabelScheme.Native v.P v.plan)
    (h : Problem.Executes) : Interpreter r := by
  have step := Active.Run.pull h (fun v : Call r => v.problem (hn v))
  exact step.congr (fun v => v.problem_input (hn v)) (fun v => v.problem_output (hn v))
    (fun v => v.problem_log (hn v))

end GI.Enumeration.Table.Transitive

end

/-!
# Feeding the transitive scheme into the listed compiler

The universal compiler receives the full active point set, the policy
of the listed marking, and the two actual side lists. Its output is
the exact profile consumed by the interpreter.
-/

noncomputable section

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM GI.RAM.First.Quartic GI.Tables
open GI.RAM.First.Quartic.LabelScheme (Source Native)

namespace Call

variable {r : Rates} (v : Call r)

theorem listed_bound {H : Type} [Group H] {n m u : ℕ}
    {ρ : RightAction H (Fin n)} {σ : RightAction H (Fin m)} {P : Layer ρ σ}
    (p : Label.Policy P u)
    (h : match p with | .listed _ => True | .natural _ => False) :
    ∀ j, Nat.card (P.children j).action.toPerm.range ≤ 2 ^ u := by
  cases p with
  | listed h' => exact h'
  | natural _ => exact False.elim h

def source : Source where
  G := v.j.w.baseGroup
  H := v.j.x.acting
  I := Fin v.k
  J := Fin v.k
  s := v.j.w.p
  d := v.j.d
  n := v.n
  m := v.m
  u := v.U
  W := v.W
  R := v.j.extended
  S := v.j.scope
  ρ := v.ρ
  σ := v.σ
  P := v.P
  M := v.τ.stabilizer v.start
  K := ⊤
  T := ⊤
  z := v.z
  r := v.rate
  t := v.j.t
  L := v.side
  B := v.side
  ho := listed_bound v.mode trivial
  ha := Label.Orbit.active v.hn
  clusters := v.clusters
  tuples := v.local_order

theorem source_input : v.source.input = v.request := by
  simp only [Source.input,source,request,R]
  rfl

theorem source_plan : v.source.plan = v.plan := by
  simp only [Source.plan,Source.mode,source,plan,built,mode,Fixed.Enumeration.Labels.policy]
  rfl

theorem source_output : v.source.output = v.profile := by
  rw [Source.output,v.source_plan]
  simp only [source,profile,R]
  rfl

theorem source_native : Native v.source.P v.source.plan = Native v.P v.plan := by
  rw [v.source_plan]
  simp only [source]
  rfl

end Call

theorem profiles {r : Rates} (h : First.Labels.Transform Source.input Source.output) :
    Profiles r := by
  intro α Γ e he
  have g := h (fun i => (e i).source) (he.congr (fun i => (e i).source_input.symm))
  exact g.congr (fun i => (e i).source_output)

theorem native {r : Rates} (h : ∀ z : Source, Native z.P z.plan) (v : Call r) :
    Native v.P v.plan :=
  Eq.mp v.source_native (h v.source)

theorem uniform (r : Rates)
    (hp : First.Labels.Transform Source.input Source.output)
    (hn : ∀ z : Source, Native z.P z.plan) (hi : Problem.Executes) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Enumeration.headerSpec r)) :=
  single (profiles hp) (interpreter (native hn) hi)

end GI.Enumeration.Table.Transitive

end

/-!
# The transitive RAM program for the enumeration table solver

A single family of programs works across all degrees, graphs, and
transitive row tables. Its fixed register reserve leaves room for
the enclosing orbit sweep. No plan compiler or interpreter is supplied
by the caller.
-/

noncomputable section

namespace GI.Enumeration.Table.Transitive

open GI.Graph.FirstPlans.Frame GI.Graph.FirstPlans.Frame.Layers
open GI.Graph.FirstPlans.Frame.Layers.Active.LabelStack
open GI.RAM.First.Quartic GI.Tables

theorem run (r : Rates) :
    ∃ width, ∀ deg k, deg + width ≤ k →
      Nonempty (SingleBlock deg k (Layers.Enumeration.headerSpec r)) :=
  uniform r LabelScheme.transform LabelScheme.native Problem.run

def width (r : Rates) := max 19 (run r).choose

theorem room (r : Rates) : 19 ≤ width r := le_max_left _ _

def block (r : Rates) {deg k : ℕ} (hk : deg + width r ≤ k) :
    SingleBlock deg k (Layers.Enumeration.headerSpec r) :=
  Classical.choice ((run r).choose_spec deg k ((Nat.add_le_add_left (le_max_right _ _) _).trans hk))

end GI.Enumeration.Table.Transitive

end

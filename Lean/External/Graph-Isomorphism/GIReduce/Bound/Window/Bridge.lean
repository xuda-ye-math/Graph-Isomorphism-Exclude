module

public import GraphIso.Wielandt.Final
public import GIReduce.Bound.Window.Direct
public import GraphIso.Solver.Sims
public import GraphIso.Programs.Window
public import GraphIso.Reductions.Data

@[expose] public section

/-!
# The full-window instance of the verified string solver

The full point list is always invariant. Binary marks are interpreted
as natural colours. The external solver returns a left coset, whose
inverses are represented by the same generators and inverse shift.
-/

namespace GI.Faithful.Window.Bridge

open GraphIso GraphIso.Cost GraphIso.Sims
open scoped Pointwise

variable (q : Task)

def mask (n : ℕ) := WinData.ofPoints n (List.range n)

theorem mask_valid (n : ℕ) : (mask n).Valid n :=
  WinData.valid_ofPoints List.nodup_range (fun _ h => List.mem_range.mp h)

theorem mask_full (n : ℕ) : (mask n).denote n = Set.univ := by
  ext i
  rw [WinData.mem_denote,mask,WinData.ofPoints_fst,List.mem_range]
  exact iff_of_true i.isLt (Set.mem_univ _)

def colours : StrData := Array.ofFn fun i => (q.mark i).toNat

theorem colours_apply (i : Fin q.n) : (colours q).denote q.n i = (q.mark i).toNat :=
  get_ofFn _ _

def generators : GensData := q.gens.map PermData.ofPerm

theorem generators_valid : GensData.AllValid q.n (generators q) := by
  intro u hu
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp hu
  exact PermData.valid_ofPerm g

theorem generated (n : ℕ) (l : GensData) :
    GensData.denote n l = listGroup (l.map (PermData.denote n)) := by
  rw [GensData.denote,listGroup]
  congr 1
  ext g
  exact List.mem_map.symm

theorem generators_eq : GensData.denote q.n (generators q) = listGroup q.gens := by
  rw [generated,generators,List.map_map]
  simp [Function.comp_def]

def decode (a : AnswerData Ty.unit) : q.Reply :=
  a.map fun c => ⟨c.2.gens.map (PermData.denote q.n),(PermData.denote q.n c.1)⁻¹⟩

def Proper (a : AnswerData Ty.unit) :=
  AnsOK ssDV q.n ((mask q.n).denote q.n) (PermData.denote q.n (PermData.ofPerm q.shift))
    ((generators q).denote q.n) ((colours q).denote q.n) ((colours q).denote q.n) a

def Short (a : AnswerData Ty.unit) :=
  ∀ c : CosetData Ty.unit, a = some c → c.2.gens.length ≤ 2*q.n*(2*q.n)

theorem mark_eq (g : Perm q.n) :
    GraphIso.Matches Set.univ g ((colours q).denote q.n) ((colours q).denote q.n) ↔ q.Matches g := by
  have hm (i j : Fin q.n) : (colours q).denote q.n i = (colours q).denote q.n j ↔
      q.mark i = q.mark j := by
    rw [colours_apply,colours_apply]
    cases q.mark i <;> cases q.mark j <;> decide
  exact ⟨fun h i => (hm _ _).mp (h i (Set.mem_univ _)),fun h i _ => (hm _ _).mpr (h i)⟩

theorem valid {a : AnswerData Ty.unit} (ha : Proper q a) (hs : Short q a) :
    q.Valid (decode q a) := by
  constructor
  · intro g
    unfold Proper at ha
    rw [mask_full,PermData.denote_ofPerm,generators_eq] at ha
    rw [← mark_eq,← GraphIso.mem_iso]
    cases a with
    | none =>
      rw [AnsOK] at ha
      rw [ha]
      exact iff_of_false id id
    | some c =>
      rw [AnsOK] at ha
      rw [← ha.2.2.2,GraphIso.mem_leftCoset_iff',generated]
      change g⁻¹ ∈ RightSet _ (PermData.denote q.n c.1)⁻¹ ↔ _
      rw [mem_rightSet,inv_inv,← Subgroup.inv_mem_iff,mul_inv_rev,inv_inv]
  · intro z hz
    obtain ⟨c,hc,rfl⟩ := Option.map_eq_some_iff.mp hz
    rw [List.length_map]
    exact hs c hc

section Observation

variable {S : Signature} {α β γ : Ty} (X : Ctx S)
    (body : α.denote → Prog S (α,β) Ty.denote β) (p : Prog S (α,β) Ty.denote γ)

def Terminates : Prop := ∃ n, (eval X.O body n p).isSome = true

theorem terminates {y : γ.denote} {c : ℕ} (h : RunsWithin X body p y c) :
    Terminates X body p := by
  obtain ⟨tr,⟨n,hn⟩,_⟩ := h
  exact ⟨n,by rw [hn]; rfl⟩

/-- A constructive observer of the result and trace of a terminating
program. Its evaluation fuel is not a cost in the operational semantics. -/
def observed (h : Terminates X body p) : γ.denote × Trace S :=
  (eval X.O body (Nat.find h) p).get (Nat.find_spec h)

theorem observed_runs (h : Terminates X body p) :
    Runs X.O body p (observed X body p h).1 (observed X body p h).2 :=
  ⟨Nat.find h,(Option.some_get (Nat.find_spec h)).symm⟩

theorem observed_eq (h : Terminates X body p) {y : γ.denote} {c : ℕ}
    (hr : RunsWithin X body p y c) :
    (observed X body p h).1 = y ∧ Trace.cost X.B (observed X body p h).2 ≤ c ∧
      Trace.CallsSatisfy X.Pre (observed X body p h).2 := by
  obtain ⟨tr,htr,hc,hp⟩ := hr
  obtain ⟨hv,he⟩ := (observed_runs X body p h).unique htr
  rw [he]
  exact ⟨hv,hc,hp⟩

end Observation

/-- A fixed string procedure with the Schreier–Sims backend.
The certificate concerns this procedure, including every backend
precondition and trace cost. -/
structure Procedure where
  α : Ty
  body : α.denote →
    Prog (groupSig Ty.unit) (α,Ty.answer Ty.unit) Ty.denote (Ty.answer Ty.unit)
  entry : Task → Prog (groupSig Ty.unit) (α,Ty.answer Ty.unit) Ty.denote (Ty.answer Ty.unit)

namespace Procedure

variable (P : Procedure)

def Certificate := ∃ c : ℕ, ∀ q : Task, ∃ z : AnswerData Ty.unit,
  RunsWithin ssCtx P.body (P.entry q) z (q.bound c) ∧ Proper q z ∧ Short q z

variable (h : P.Certificate)

include h in
theorem total : Terminates ssCtx P.body (P.entry q) := by
  obtain ⟨c,hc⟩ := (show P.Certificate from h)
  obtain ⟨_,hr,_⟩ := hc q
  exact terminates _ _ _ hr

def result := observed ssCtx P.body (P.entry q) (P.total q h)

def solver : Solver where
  run q :=
    let r := P.result q h
    (decode q r.1,Trace.cost ssCtx.B r.2)

theorem realized :
    Runs ssCtx.O P.body (P.entry q) (P.result q h).1 (P.result q h).2 ∧
      Trace.CallsSatisfy ssCtx.Pre (P.result q h).2 ∧
      ((P.solver h).run q).2 = Trace.cost ssCtx.B (P.result q h).2 := by
  refine ⟨observed_runs _ _ _ _,?_,rfl⟩
  obtain ⟨c,hc⟩ := (show P.Certificate from h)
  obtain ⟨_,hr,_⟩ := hc q
  exact (observed_eq _ _ _ _ hr).2.2

theorem correct : (P.solver h).Correct := by
  intro x
  obtain ⟨c,hc⟩ := (show P.Certificate from h)
  obtain ⟨y,hr,ho,hs⟩ := hc x
  have he : (P.result x h).1 = y := (observed_eq _ _ _ _ hr).1
  change x.Valid (decode x (P.result x h).1)
  rw [he]
  exact valid x ho hs

theorem priced : ∃ c, (P.solver h).Priced c := by
  obtain ⟨c,hc⟩ := (show P.Certificate from h)
  refine ⟨c,fun x => ?_⟩
  obtain ⟨_,hr,_⟩ := hc x
  exact (observed_eq _ _ _ _ hr).2.1

end Procedure

open GraphIso.Main GraphIso.Wielandt

def procedure : Procedure where
  α := hinstTy Ty.unit
  body := mainBody (thrQP 192 181) Ty.denote
  entry q := mainEntry Ty.unit Ty.denote ((colours q,colours q),mask q.n,
    PermData.ofPerm q.shift,q.n,generators q)

theorem certified : procedure.Certificate := by
  obtain ⟨c,hc⟩ := mainSolve_qp_exp_gensJ 192 181 jq_plb
  refine ⟨c,fun x => ?_⟩
  have hi : IsInvariant ((generators x).denote x.n) ((mask x.n).denote x.n) := by
    rw [mask_full]
    exact isInvariant_univ _
  obtain ⟨z,hr,ho,hs⟩ := hc qpHypJ_final (xy := (colours x,colours x))
    (mask_valid x.n) (PermData.valid_ofPerm x.shift) (generators_valid x) hi
  refine ⟨z,hr.mono (Nat.add_le_add_right ?_ _),ho,hs⟩
  rw [generators,List.length_map]
  exact genCost_le _ _

def algorithm : Solver := procedure.solver certified

theorem correct : algorithm.Correct := procedure.correct certified

theorem priced : ∃ c, algorithm.Priced c := procedure.priced certified

theorem realized :
    let z := procedure.result q certified
    Runs ssCtx.O (mainBody (thrQP 192 181) Ty.denote) (procedure.entry q) z.1 z.2 ∧
      Trace.CallsSatisfy ssCtx.Pre z.2 ∧ (algorithm.run q).2 = Trace.cost ssCtx.B z.2 :=
  procedure.realized q certified

end GI.Faithful.Window.Bridge


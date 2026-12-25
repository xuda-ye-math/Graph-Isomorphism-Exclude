module

public import GIMachine.Window.Table
public import GITheory.Group.Sift.Schreier
public import GITheory.Table.Branches
public import GraphIso.Reductions.Data
public import GraphIso.Cost.WellFormed
public import GraphIso.Cost.Spec

@[expose] public section

/-!
# Shared interface of the first-table cell computation

The closed procedure sees the two zero-based row indices, both degrees
and the numbered columns. Its reply contains only the faithful coordinate.
The caller compares colours separately.
-/

namespace GI.RAM.First

open Window GraphIso GraphIso.Cost

abbrev Column := Ty.prod Ty.perm Ty.perm
abbrev Columns := Ty.list Column
abbrev Input := Ty.prod .nat (.prod .nat (.prod .nat (.prod .nat Columns)))
abbrev Output := Ty.answer .unit
abbrev Code (var : Ty → Type) := Prog Signature.empty (.unit,.unit) var

def base : WfProc Signature.empty .unit .unit where
  proc _ x := .ret x
  wf _ _ _ _ := .ret (List.Mem.head _)

def volume (p x m : ℕ) := 16+p+x+m

def action (p x : ℕ) : RightAction (Table p × Table x) (Fin x) :=
  RightAction.ofPerm (MonoidHom.snd _ _)

variable {p x : ℕ}

def column (g : Table p × Table x) : Column.denote :=
  (PermData.ofPerm g.1,PermData.ofPerm g.2)

def columns (ps : List (Table p × Table x)) : Columns.denote := ps.map column

def input (ps : List (Table p × Table x)) (i j : Fin x) : Input.denote :=
  (i.val,j.val,p,x,columns ps)

def reps (ps : List (Table p × Table x)) (i : Fin x) :=
  Sift.orbitReps (action p x) i ps

def transport (ps : List (Table p × Table x)) (i j : Fin x) :
    Option (GeneratorCoset (Table p)) :=
  ((reps ps i).find? fun g => decide ((action p x).act i g = j)).map fun z =>
    ⟨(Sift.stabilizerList (action p x) i ps).map Prod.fst,z.1⟩

def answer (r : Option (GeneratorCoset (Table p))) : Output.denote :=
  r.map fun z => (PermData.ofPerm z.rep⁻¹,p,z.generators.map PermData.ofPerm,())

structure CellSolver where
  entry : (var : Ty → Type) → var Input → Code var Output
  entry_wf : ∀ {v w : Ty → Type} (a : v Input) (b : w Input),
    Prog.Wf true [⟨Input,a,b⟩] (entry v a) (entry w b)
  k : ℕ
  run : ∀ {p x : ℕ} (ps : List (Table p × Table x)) (i j : Fin x),
    ∃ tr : Trace Signature.empty,
      Runs Ctx.empty.O (base.proc Ty.denote) (entry Ty.denote (input ps i j))
        (answer (transport ps i j)) tr ∧ tr.localCost ≤ (volume p x ps.length)^k

end GI.RAM.First

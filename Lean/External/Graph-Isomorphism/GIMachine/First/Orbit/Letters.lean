module

public import GIMachine.First.Orbit.Pair

@[expose] public section

/-!
# The ordered alphabet of a paired action

A map over encoded columns is specified on actual permutation pairs.
The decoder below is used only in the proof of the map rule.
-/

namespace GI.RAM.First.Orbit

open Window GraphIso GraphIso.Cost GraphIso.Programs

variable {p x : ℕ} {var : Ty → Type} {b : Ty}

def readPair (p x : ℕ) (v : Column.denote) : Table p × Table x :=
  (PermData.denote p v.1,PermData.denote x v.2)

theorem read_column (g : Table p × Table x) : readPair p x (column g) = g := by
  simp [readPair,column]

theorem columns_length (ps : List (Table p × Table x)) : (columns ps).length = ps.length :=
  List.length_map _

theorem map_run (ps : List (Table p × Table x))
    (f : Column.denote → Code Ty.denote b) (F : Table p × Table x → b.denote)
    {c : ℕ} (hf : ∀ g ∈ ps, RunsWithin Ctx.empty (base.proc Ty.denote)
      (f (column g)) (F g) c) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (mapList (a' := Column) (columns ps) f) (ps.map F) (ps.length*(c+3)+2) := by
  have hr := Programs.RunsWithin.mapList_le (a' := Column) (b' := b)
    (X := Ctx.empty) (body := base.proc Ty.denote) (xs := columns ps)
    (f := f) (F := F ∘ readPair p x) (c := c) (by
      intro v hv
      obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hv
      rw [Function.comp_apply,read_column]
      exact hf _ hg)
  rw [columns_length] at hr
  exact hr.of_eq (by simp [columns,List.map_map,Function.comp_def,read_column])

def alphabet (ps : var Columns) : Code var Columns :=
  .bind (mapList ps invert) fun ys => .op2 .append ps ys

theorem alphabet_wf {v w : Ty → Type} {Γ : WfCtx v w} {s₁ : v Columns} {s₂ : w Columns}
    (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) : Prog.Wf true Γ (alphabet s₁) (alphabet s₂) := by
  exact .bind (wf_mapList hs (fun _ _ _ _ h => invert_wf h)) fun _ _ =>
    .prim _ (.cons (by simp [hs]) (.cons (by simp) .nil))

theorem alphabet_run (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (alphabet (columns ps)) (columns (Sift.letters ps)) (13*ps.length+3) := by
  refine RunsWithin.bind_le
    (map_run ps invert (fun g => column g⁻¹) (fun g _ => invert_run g))
    (RunsWithin.prim_le ?_ le_rfl) ?_
  · simp [Prim.eval,columns,Sift.letters,List.map_map,Function.comp_def]
  · simp only [Prim.cost,Args.head_cons]
    have hs := columns_length ps
    omega

end GI.RAM.First.Orbit

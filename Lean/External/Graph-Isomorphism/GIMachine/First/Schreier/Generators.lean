module

public import GIMachine.First.Schreier.Residual
public import GIMachine.First.Orbit.Flat
public import GIMachine.First.Orbit.Letters

@[expose] public section

/-!
# Projecting the full ordered stabilizer list

There is one block per stored representative, in transversal order.
Each block visits the input generators followed by their inverses.
Keeping all repetitions and identity entries gives literal list equality.
-/

namespace GI.RAM.First.Schreier

open Window GraphIso GraphIso.Cost GraphIso.Programs

def generators {var : Ty → Type} (p x i : var .nat) (ps rs : var Columns) :
    Code var Ty.gens :=
  .bind (Orbit.alphabet ps) fun letters =>
  Orbit.flat rs fun r => mapList letters (correction p x i rs r)

theorem generators_wf {v w : Ty → Type} {Γ : WfCtx v w}
    {p₁ x₁ i₁ : v .nat} {p₂ x₂ i₂ : w .nat} {s₁ r₁ : v Columns} {s₂ r₂ : w Columns}
    (hp : ⟨.nat,p₁,p₂⟩ ∈ Γ) (hx : ⟨.nat,x₁,x₂⟩ ∈ Γ)
    (hi : ⟨.nat,i₁,i₂⟩ ∈ Γ) (hs : ⟨Columns,s₁,s₂⟩ ∈ Γ) (hr : ⟨Columns,r₁,r₂⟩ ∈ Γ) :
    Prog.Wf true Γ (generators p₁ x₁ i₁ s₁ r₁) (generators p₂ x₂ i₂ s₂ r₂) := by
  refine .bind (Orbit.alphabet_wf hs) fun _ _ =>
    Orbit.flat_wf (by simp [hr]) fun _ h _ _ hu =>
      wf_mapList (h (List.Mem.head _)) fun _ h' _ _ ha => ?_
  exact correction_wf (h' (h (by simp [hp]))) (h' (h (by simp [hx])))
    (h' (h (by simp [hi]))) (h' (h (by simp [hr]))) (h' hu) ha

def generatorBill (p x m k : ℕ) :=
  13*m+3 + (k*(2*m*(unitCost p x k + 3)+2 + 2*m+3)+2)

variable {p x : ℕ}

theorem generators_run (i : Fin x) (ps rs : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (generators p x i.val (columns ps) (columns rs))
      ((Sift.schreierList (action p x) i ps rs).map project)
      (generatorBill p x ps.length rs.length) := by
  let F := fun r => (Sift.letters ps).map fun a =>
    project (Sift.residual (action p x) i rs (r*a))
  have hw (r : Table p × Table x) (_ : r ∈ rs) :
      RunsWithin Ctx.empty (base.proc Ty.denote)
        (mapList (columns (Sift.letters ps)) (correction p x i.val (columns rs) (column r)))
        (F r) (2*ps.length*(unitCost p x rs.length + 3)+2) := by
    rw [← Sift.letters_length]
    exact Orbit.map_run _ _ _ (fun a _ => correction_run i rs r a)
  have hl (r : Table p × Table x) (_ : r ∈ rs) : (F r).length ≤ 2*ps.length := by
    simp [F]
  unfold generators generatorBill
  run_step (Orbit.alphabet_run ps)
  exact (Orbit.flat_run rs _ F hw hl).of_eq
    (by simp [Sift.schreierList,List.map_flatMap,List.map_map,F,Function.comp_def])

theorem stabilizer_run (i : Fin x) (ps : List (Table p × Table x)) :
    RunsWithin Ctx.empty (base.proc Ty.denote)
      (generators p x i.val (columns ps) (columns (reps ps i)))
      (((Sift.stabilizerList (action p x) i ps).map Prod.fst).map PermData.ofPerm)
      (generatorBill p x ps.length (reps ps i).length) := by
  rw [List.map_map]
  exact generators_run i ps (reps ps i)

end GI.RAM.First.Schreier

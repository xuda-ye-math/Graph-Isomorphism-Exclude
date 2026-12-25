module

public import GIMachine.Quartic.Solvable.Evaluate.Affine
public import GIMachine.First.Atom.Probe.Tables

@[expose] public section

/-!
# Assembling affine data from single generator evaluations

The same assembly is used for the stabilizer and its numbered image.
Both the matrix list and the cocycle list follow the given generator
order, including repetitions.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine

open Formula Image GI.RAM.Quartic GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}

theorem Data.ofEvaluations (hp : Num Γ p) (hm : Num Γ m)
    (hw : Num Γ (fun i => (M i).coords.tests.length))
    (hs : PermList Γ (fun i => (M i).gens.map (u i)))
    (hb : Word Γ (fun i => Elimination.rows (M i).coords.tests (M i).coords.gens))
    (ht : Word Γ (fun i => Elimination.row (M i).coords.tests (x i).target))
    (evaluate : ∀ {β : Type} (Δ : Context β) (e : β → α) (r : Γ.Key → Δ.Key),
      (∀ k t, Δ.val (r k) t = Γ.val k (e t)) →
      ∀ g : ∀ t, (M (e t)).G, Scan.Table Δ (fun t => u (e t) (g t)) →
        Word Δ (fun t => imageWord (M (e t)) (g t)) ∧
        Word Δ (fun t => row (M (e t)).coords ((x (e t)).f (g t)))) :
    Data Γ u x := by
  let l := fun i => (M i).gens
  let n := fun i => (l i).length
  have hn := Atom.Probe.count (l := l) (f := fun i => u i) hs
  have hg := Atom.Probe.entries (l := l) (f := fun i => u i) hs hm
  obtain ⟨ha,hf⟩ := evaluate (Γ.bindFin n) Sigma.fst some (fun _ _ => rfl)
    (fun t => (l t.1).get t.2) hg
  exact ⟨hp,hm,hw,hs,hb,
    Elimination.map_rows (l := l) (cs := fun i => (M i).coords.tests)
      (fun i => (x i).f) hn hf,
    collect Codec.nat.list.list l (fun i g => (images (M i) g).map (values (M i).coords)) hn ha,
    ht⟩

end GI.RAM.First.Quartic.Inflation.Affine

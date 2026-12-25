module

public import GIMachine.Quartic.Solvable.Evaluate.Cursor
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Computing bounded auxiliary words in a permutation group

A base traversal repeatedly evaluates a transversal representative and
replaces the current generators by compressed Schreier generators. The
loop state has polynomial size in the domain, generator count and the
single-word capacity. The group itself need never be enumerated.
-/

noncomputable section

namespace GI.RAM.Quartic.Evaluate

open Formula First First.Atom First.Image First.Labels Aligned.Common

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).v.G}

theorem sift (o : Operations Γ M) (h : Tagged Γ M s)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (inside : ∀ a, g a ∈ listGroup (s a)) :
    Word Γ (fun a => (M a).tag (g a)) := by
  let c := fun a => Cursor.mk (M := M a) (s a) 1
  let n := fun a => (M a).v.D.points.length
  let w := fun a i => ((c a).block (g a) i).wire
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  let b := fun a => (s a).length + (M a).v.n * (M a).v.n
  have hb : Num Γ b := h.count.add (o.degree.mul o.degree)
  have hn : Num Γ n := o.degree.congr fun a => (M a).v.size.symm.trans (M a).v.D.length.symm
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    have ops := o.pull (Δ := Δ) Sigma.fst (some ∘ some) (fun _ _ => rfl)
    have ix := (Num.finIndex Γ n).pull (Δ := Δ) id some (fun _ _ => rfl)
    let x := fun z : Σ a, Fin (n a) => (M z.1).v.D.points.get z.2
    have hx : Num Δ (fun z => ((M z.1).v.e (x z)).val) :=
      ix.congr fun z => (Cursor.index (M z.1) z.2).symm
    have target := Word.pull hg (Δ := Δ) Sigma.fst (some ∘ some) (fun _ _ => rfl)
    have hold : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    apply (Cursor.advance ops (fun z => (c z.1).block (g z.1) z.2.val)
      (fun z => g z.1) x hx target hold).congr
    intro z
    exact congrArg Cursor.wire ((c z.1).step (g z.1) z.2).symm
  have small (a : α) (i : ℕ) (_ : i ≤ n a) : (w a i).length ≤ Cursor.allowance (M a) (b a) :=
    Cursor.bound _ _ ((c a).walk_bound (g a) _ (b a) (Nat.le_add_left _ _)
      (Nat.le_add_right _ _))
  have done := Word.iterateFin (v := w) (Cursor.initial o s h) hn step (Cursor.space o hb) small
  apply (readPair (readPair done).2).1.congr
  intro a
  have hmem : g a * (c a).acc⁻¹ ∈ listGroup (s a) := by simpa [c] using inside a
  exact congrArg (M a).tag ((c a).exact_acc (g a) hmem)

theorem evaluate (o : Operations Γ M) (h : Tagged Γ M s)
    (generated : ∀ a, listGroup (s a) = ⊤)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a))) :
    Word Γ (fun a => (M a).tag (g a)) :=
  sift o h g hg (fun a => by rw [generated]; exact Subgroup.mem_top _)


end GI.RAM.Quartic.Evaluate

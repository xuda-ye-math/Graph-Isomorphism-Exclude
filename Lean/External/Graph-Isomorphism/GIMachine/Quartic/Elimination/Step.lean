module

public import GIMachine.Quartic.Elimination.Project
public import GIMachine.Quartic.Elimination.Size
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Polynomial RAM iteration over the equation columns

A machine step either leaves all three tables unchanged or saves the
first successful pivot and updates each current row. The traversal uses
the original column count, so zero-width inputs need no exception.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {cs ds : ∀ a, List (V a →ₗ[ZMod (p a)] ZMod (p a))} {xs ys : ∀ a, List (V a)}

theorem step (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length))
    {j : ∀ a, Fin (cs a).length} (hj : Num Γ (fun a => (j a).val))
    (hw : Word Γ (fun a => frame (cs a) (ds a) (xs a) (ys a))) :
    Word Γ (fun a => next (cs a) (ds a) (xs a) (ys a) ((cs a).get (j a))) := by
  obtain ⟨hx,hy,hz⟩ := read_frame hw
  let f := fun a => (cs a).get (j a)
  apply by_pivot (xs := xs) f (count hx) (column hc hx (j := j) hj)
  · intro β e he
    apply (hw.reindex e).congr
    intro b
    have eq := he b
    unfold pivot f at eq
    rw [next, pivot, eq, projectRows, eq, Option.toList_none,List.append_nil]
    rfl
  · intro β e i hi he
    have eq := project (Γ := Γ.reindex e) (V := fun b => V (e b)) (p := fun b => p (e b))
      (cs := fun b => cs (e b)) (ds := fun b => cs (e b)) (xs := fun b => xs (e b))
      (i := i) (j := fun b => j (e b)) (hp.reindex e) (hc.reindex e) (hc.reindex e)
      (hx.reindex e) (hx.reindex e) (hj.reindex e) hi he
    have out := project (Γ := Γ.reindex e) (V := fun b => V (e b)) (p := fun b => p (e b))
      (cs := fun b => cs (e b)) (ds := fun b => ds (e b)) (xs := fun b => xs (e b))
      (i := i) (j := fun b => j (e b)) (hp.reindex e) (hc.reindex e) (hd.reindex e)
      (hx.reindex e) (hy.reindex e) (hj.reindex e) hi he
    have keep := row_at (Γ := Γ.reindex e) (V := fun b => V (e b)) (p := fun b => p (e b))
      (cs := fun b => ds (e b)) (xs := fun b => xs (e b)) (i := i)
      (hd.reindex e) (hy.reindex e) hi
    apply (write_frame eq out (append_rows (hz.reindex e) (singleton keep))).congr
    intro b
    have e' := he b
    unfold f at e'
    rw [next,e',Option.toList_some]

theorem iterate (hp : Num Γ p) (hc : Num Γ (fun a => (cs a).length))
    (hd : Num Γ (fun a => (ds a).length)) (hx : Word Γ (fun a => rows (cs a) (xs a)))
    (hy : Word Γ (fun a => rows (ds a) (xs a))) :
    Word Γ (fun a => frame (cs a) (ds a) (retained (cs a) (xs a)) (saved (cs a) (xs a))) := by
  let m := fun a => (cs a).length
  let v := fun a => stage (cs a) (ds a) (xs a)
  let Δ := (Γ.bindFin m).adjoin (fun z => v z.1 z.2.val)
  have beginWord : Word Γ (fun a => v a 0) :=
    (write_frame hx hy (empty ds)).congr fun _ => (stage_zero ..).symm
  have nextWord : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let u := fun z : Σ a, Fin (m a) => (cs z.1).take z.2.val
    have hj : Num Δ (fun z => z.2.val) := (Num.finIndex Γ m).pull id some (fun _ _ => rfl)
    have hp' : Num Δ (fun z => p z.1) := (hp.liftFin m).pull id some (fun _ _ => rfl)
    have hc' : Num Δ (fun z => m z.1) := (hc.liftFin m).pull id some (fun _ _ => rfl)
    have hd' : Num Δ (fun z => (ds z.1).length) := (hd.liftFin m).pull id some (fun _ _ => rfl)
    have h := step (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
      (cs := fun z => cs z.1) (ds := fun z => ds z.1)
      (xs := fun z => retained (u z) (xs z.1)) (ys := fun z => saved (u z) (xs z.1))
      (j := Sigma.snd) hp' hc' hd' hj (Word.input Δ none)
    exact h.congr fun z => (stage_step (cs z.1) (ds z.1) (xs z.1) z.2).symm
  have run := Word.iterateFin (v := v) beginWord hc nextWord
    (bound_num hp (count hx) hc hd) (fun _ _ _ => stage_bound ..)
  exact run.congr fun _ => stage_last ..

end GI.RAM.Quartic.Elimination

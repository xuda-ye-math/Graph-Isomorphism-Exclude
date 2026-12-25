module

public import GIMachine.Auxiliary.SingleExponential.Components.Lift.Stabilizer
public import GIMachine.First.Atom.Strip.Iterate

@[expose] public section

/-!
# Bounded traversal of the full faithful base

Only the lifted accumulator and the compressed lifted generators
survive a point. Their size depends on the degree, the number of
input generators and one tag capacity.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Components.Lift

open Formula First First.Atom First.Image First.Labels Quartic Quartic.Aligned.Common

namespace Cursor

section

variable {M : Model} (q : Cursor M)

def wire :=
  pair ((Codec.permutation M.v.n).put (M.label q.acc)) (pair (M.tag q.acc) (M.pack q.gens))

def allowance (M : Model) (b : ℕ) :=
  2 * (M.v.n + 1 + M.v.n * (M.v.n+1)) + 1 + (2*M.cap + 1 + M.room b)

theorem bound (b : ℕ) (hb : q.gens.length ≤ b) :
    q.wire.length ≤ allowance M b := by
  rw [wire,pair_length,pair_length,allowance]
  exact Nat.add_le_add
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Codec.permutation_length_le _)) _)
    (Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left _ (M.bound q.acc)) _)
      (M.pack_bound q.gens b hb))

end

variable {α : Type} {Γ : Context α} {M : α → Model} (o : Operations Γ M)

include o

theorem space {b : α → ℕ} (hb : Num Γ b) : Num Γ (fun a => allowance (M a) (b a)) :=
  let one := Num.const Γ 1
  let two := Num.const Γ 2
  let d := o.degree.add one
  ((two.mul (d.add (o.degree.mul d))).add one).add
    (((two.mul o.capacity).add one).add (o.room hb))

theorem initial (s : ∀ a, List (M a).E) (h : Tagged Γ M s) :
    Word Γ (fun a => (Cursor.mk (M := M a) (s a) 1).wire) := by
  have ht : Scan.Table Γ (fun a => (M a).label 1) :=
    Word.congr (Scan.Table.identity o.degree) fun a =>
      congrArg (Codec.permutation (M a).v.n).put (map_one _).symm
  exact writePair ht (writePair o.one h.pack)

theorem advance (q : ∀ a, Cursor (M a)) (g : ∀ a, (M a).v.G)
    (x : ∀ a, (M a).v.X) (hx : Num Γ (fun a => ((M a).v.e (x a)).val))
    (hg : Scan.Table Γ (fun a => (M a).v.act (g a)))
    (hw : Word Γ (fun a => (q a).wire)) :
    Word Γ (fun a => ((q a).next (g a) (x a)).wire) := by
  obtain ⟨ha,rest⟩ := readPair hw
  obtain ⟨ht,hl⟩ := readPair rest
  have hs : Tagged Γ M (fun a => (q a).gens) := Tagged.read hl
  have acc : Scan.Table Γ (fun a => (M a).label (q a).acc) := ha
  let diff := fun a => g a * ((M a).down (q a).acc)⁻¹
  have hd : Scan.Table Γ (fun a => (M a).v.act (diff a)) := by
    apply Word.congr (hg.mul (acc.inv o.degree) o.degree)
    intro a
    simp only [diff,Model.label,MonoidHom.comp_apply,map_mul,map_inv]
  obtain ⟨hp,hr⟩ := (hs.orbit o x hx).representative o x hx (fun a => (M a).one _ _) diff hd
  let r := fun a => (q a).rep (g a) (x a)
  have perm : Scan.Table Γ (fun a => (M a).label (r a * (q a).acc)) := by
    apply Word.congr (hp.mul acc o.degree)
    intro a
    simp only [r,rep,diff,map_mul]
  have tag := o.mul r (fun a => (q a).acc) hr ht
  exact writePair perm (writePair tag (hs.fix o x hx).pack)

end Cursor

variable {α β : Type} {Γ : Context α} {Δ : Context β}
    {M : α → Model} {s t : ∀ a, List (M a).E}

theorem sift (o : Operations Γ M) (h : Tagged Γ M s)
    (g : ∀ a, (M a).v.G) (hg : Scan.Table Γ (fun a => (M a).v.act (g a))) :
    Word Γ (fun a => (M a).tag ((M a).lift (s a) (g a))) := by
  let c := fun a => Cursor.mk (M := M a) (s a) 1
  let n := fun a => (M a).v.D.points.length
  let w := fun a i => ((c a).block (g a) i).wire
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  let b := fun a => (s a).length + (M a).v.n * (M a).v.n
  have hb : Num Γ b := h.count.add (o.degree.mul o.degree)
  have hn : Num Γ n := o.degree.congr fun a => (M a).v.size.symm.trans (M a).v.D.length.symm
  have step : Word Δ (fun z => w z.1 (z.2.val+1)) := by
    let inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
    have ix := (Num.finIndex Γ n).pull (Δ := Δ) id some (fun _ _ => rfl)
    let x := fun z : Σ a, Fin (n a) => (M z.1).v.D.points.get z.2
    have hx : Num Δ (fun z => ((M z.1).v.e (x z)).val) :=
      ix.congr fun z => (Evaluate.Cursor.index (M z.1).plain z.2).symm
    have hold : Word Δ (fun z => w z.1 z.2.val) := Word.input Δ none
    apply (Cursor.advance (o.weaken inc) (fun z => (c z.1).block (g z.1) z.2.val)
      (fun z => g z.1) x hx (Word.weaken hg inc) hold).congr
    intro z
    exact congrArg Cursor.wire ((c z.1).step (g z.1) z.2).symm
  have small (a : α) (i : ℕ) (_ : i ≤ n a) : (w a i).length ≤ Cursor.allowance (M a) (b a) :=
    Cursor.bound _ _ ((c a).length (g a) _ (b a) (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have done := Word.iterateFin (v := w) (Cursor.initial o s h) hn step (Cursor.space o hb) small
  exact (readPair (readPair done).2).1

end GI.RAM.Auxiliary.SingleExponential.Components.Lift

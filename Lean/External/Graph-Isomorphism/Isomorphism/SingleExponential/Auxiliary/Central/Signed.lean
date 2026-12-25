module

public import Isomorphism.SingleExponential.Auxiliary.Central.Generators

@[expose] public section

/-!
# Evaluating a signed lift at any displayed label

The bracket subgroup is obtained by a bounded ordered normal closure.
Every stage stores a short list of faithful labels together with their
signed matrices. Perfection makes the resulting list generate the whole
group, so one final sift computes the requested label's matrix.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Lifts

open Formula First First.Image GI.Faithful GI.RAM.Quartic
open GI.Auxiliary.SingleExponential GI.FiniteAlgebra GI.Auxiliary.Projection GI.Position.Batches

namespace Problem

variable (P : Problem)

abbrev generators (s : List P.v.G) := NormalList.bracket P.v.D.ρ P.v.D.points s s s

theorem generated (s : List P.v.G) (hs : listGroup s = ⊤) :
    listGroup (P.generators s) = ⊤ := by
  have : (listGroup s).Normal := by rw [hs]; infer_instance
  have : Group.IsPerfect P.v.G := P.hs.perfect
  rw [generators,NormalList.bracket_correct _ _ _ P.v.D.faithful P.v.D.covers hs,hs]
  exact Group.IsPerfect.commutator_eq_top

end Problem

namespace Given

variable {α : Type} {Γ : Formula.Context α} {P : α → Problem}
    {s t : ∀ i, List (P i).v.G} {u : ∀ i, (P i).v.G → (P i).s.operators}
    (a : Given Γ P s u)

include a

theorem short (b : Evaluate.Tagged Γ (fun i => (P i).model) t) :
    Evaluate.Tagged Γ (fun i => (P i).model)
      (fun i => (P i).v.D.reduce (t i)) :=
  b.subset a.operations (Atom.Probe.short (fun i => (P i).v) t a.degree b.perms)
    (fun _ => (compressWith_sublist _ _).subset)

theorem closure :
    Evaluate.Tagged Γ (fun i => (P i).model) (fun i => (P i).generators (s i)) := by
  let l := fun i => NormalList.stages (P i).v.D.ρ (P i).v.D.points (s i)
    (NormalList.commutators (s i) (s i))
  let w := fun i j => (P i).model.pack (l i j)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have n := a.degree.congr (n := fun i => Fintype.card (P i).v.X) (fun i => (P i).v.size.symm)
  have m := n.mul n
  apply Evaluate.Tagged.read
  refine Word.iterate (v := w) (a.short a.brackets).pack m ?_ (a.operations.room m) ?_
  · have old : Evaluate.Tagged Δ (fun z => (P z.1).model) (fun z => l z.1 z.2) :=
      Evaluate.Tagged.read (Word.input Δ none)
    have b := a.pull (Δ := Δ) Prod.fst some (fun _ _ => rfl)
    exact (b.short (b.expanded old)).pack
  · intro i j _
    apply Evaluate.Model.pack_bound
    simpa only [Nat.card_eq_fintype_card] using
      NormalList.length_le (P i).v.D.ρ (P i).v.D.points (s i)
        (NormalList.commutators (s i) (s i)) (P i).v.D.faithful (P i).v.D.covers j

end Given

theorem signed {α : Type} {Γ : Formula.Context α} (P : α → Problem)
    (h : Visible Γ (fun i => (P i).s)) (hd : Num Γ (fun i => (P i).v.n))
    (s : ∀ i, List (P i).v.G) (hs : ∀ i, listGroup (s i) = ⊤)
    (hl : PermList Γ (fun i => (s i).map (P i).v.act))
    (u : ∀ i, (P i).v.G → (P i).s.operators)
    (hu : ∀ i g, Model.Matches (P i).ρ g (u i g))
    (he : Word (Γ.bindFin fun i => (s i).length)
      (fun z => (P z.1).s.op (u z.1 ((s z.1).get z.2))))
    (g : ∀ i, (P i).v.G) (hg : Scan.Table Γ (fun i => (P i).v.act (g i))) :
    Word Γ (fun i => (P i).s.op ((P i).signed.matrix (g i))) :=
  let a : Given Γ P s u := ⟨h,hd,hl,hu,he⟩
  Evaluate.evaluate a.operations a.closure (fun i => (P i).generated _ (hs i)) g hg

end GI.RAM.Auxiliary.SingleExponential.Lifts

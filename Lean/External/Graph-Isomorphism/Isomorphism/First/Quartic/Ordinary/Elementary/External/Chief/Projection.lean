module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Search
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Chief.Restart
public import GIMachine.Quartic.Affine.Principal.Size

@[expose] public section

/-!
# Computing the actual composite restriction and projected matrices
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Chief

private theorem exists_child {X : Type*} {x : Option X} (h : x ≠ none) :
    ∃ y, x = some y := by
  cases x with
  | none => contradiction
  | some y => exact ⟨y,rfl⟩

variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}

variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (hn : ∀ i, 0 < (M i).dimension)
    (refines : Refines)

include h v refines

theorem restarted (C : ∀ i, (M i).Restriction) (r : Principal.Recorded Γ u C) :
    Principal.Recorded Γ u (fun i => restart (C i)) := by
  let A := fun i => (search (C i).child (C i).simple (C i).positive).answer.getLeft?
  have w := searchWord r.child (fun i => (v i).child (C i))
    (fun i => (C i).simple) (fun i => (C i).positive) refines
  apply Principal.Recorded.read
  apply cases_word (noChild (M := fun i => (C i).child)
    (u := fun i => (u i).comp (C i).embed) A w)
  · apply (r.write.reindex Subtype.val).congr
    intro i
    have e := i.property
    unfold A at e
    simp only [restart,e,Function.comp_apply]
  let e := @Subtype.val α (fun i => A i ≠ none)
  choose S hS using fun i => exists_child (show A (e i) ≠ none from i.property)
  have w' : Word (Γ.reindex e)
      (fun i => Principal.record ((u (e i)).comp (C (e i)).embed) (S i).toRestriction) := by
    apply ((w.reindex e).drop (Num.const _ 1)).congr
    intro i
    change (report _ (A (e i))).drop 1 = _
    rw [hS]
    rfl
  have t := Principal.Recorded.comp (h.reindex e)
    (r.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl))
    (Principal.Recorded.read (r := fun i => (S i).toRestriction) w')
  apply t.write.congr
  intro i
  have eq := hS i
  unfold A at eq
  dsimp only [restart,e] at eq ⊢
  rw [eq]

theorem projection :
    Principal.Recorded Γ u (fun i => (descend (M i) (hs i) (hn i)).last) := by
  let q := fun i n => restart^[n] (Frame.Restriction.refl (M i) (hs i) (hn i))
  let w := fun i n => Principal.record (u i) (q i n)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => w z.1 z.2)
  have hd : Data Δ (M := fun z => M z.1) (fun z => u z.1) (fun z => x z.1) :=
    h.pull Prod.fst some (fun _ _ => rfl)
  have old : Principal.Recorded Δ (M := fun z => M z.1) (fun z => u z.1)
      (fun z => q z.1 z.2) := Principal.Recorded.read (Word.input Δ none)
  have go : Word Δ (fun i => w i.1 (i.2+1)) := by
    apply (restarted hd (fun z => v z.1) refines (fun z => q z.1 z.2) old).write.congr
    intro i
    simp only [w,q,Function.iterate_succ_apply']
  have initial := (Principal.Recorded.start h hs hn).write
  have bound : ∀ i n, n ≤ (M i).dimension →
      (w i n).length ≤ (Principal.space (M i) (m i)) ^ 17 :=
    fun i n _ => Principal.record_bound (u i) (v i) (q i n)
  apply Principal.Recorded.read
  apply (Word.iterate (v := w) initial h.dimension go (Principal.bound_num h) bound).congr
  intro i
  exact congrArg (Principal.record (u i)) (iterates (hs i) (hn i))

end GI.RAM.First.Quartic.Inflation.Affine.ChiefScan

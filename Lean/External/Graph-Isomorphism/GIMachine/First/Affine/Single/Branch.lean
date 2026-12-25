module

public import GIMachine.First.Affine.Single.Interface
public import GIMachine.First.Affine.Chart.Compile

@[expose] public section

/-!
# Selecting a column marking by the locator test

The two possible coordinate systems can have different numbers of
points and clusters. The test is recomputed in a point query, but it
depends only on the original column data.
-/

namespace GI.RAM.First.Affine.Single

open Formula GI.Tables GI.Tables.Fixed

variable {α : Type} {Γ : Context α}

theorem indexed_cases {P : α → Prop} {n : α → ℕ} (hp : Num Γ (fun i => Image.bit (P i)))
    (f : ∀ i, Fin (n i) → ℕ)
    (yes : Num ((Γ.reindex (@Subtype.val α P)).bindFin fun i => n i.val)
      (fun j => f j.1.val j.2))
    (no : Num ((Γ.reindex (@Subtype.val α (fun i => ¬P i))).bindFin fun i => n i.val)
      (fun j => f j.1.val j.2)) :
    Num (Γ.bindFin n) (fun j => f j.1 j.2) := by
  apply Image.cases_word (P := fun j => P j.1) (hp.liftFin n)
  · refine yes.ones.pull (fun j : {j : Σ i, Fin (n i) // P j.1} => ⟨⟨j.val.1,j.property⟩,j.val.2⟩) (fun k => k) ?_
    rintro (_|_) _ <;> rfl
  · refine no.ones.pull (fun j : {j : Σ i, Fin (n i) // ¬P j.1} => ⟨⟨j.val.1,j.property⟩,j.val.2⟩) (fun k => k) ?_
    rintro (_|_) _ <;> rfl

theorem Marked.congr {G : α → Type} [∀ i, Group (G i)]
    {M N : ∀ i, Label.Marking (G i)} {g : ∀ i, G i}
    (h : Marked Γ M g) (e : ∀ i, N i = M i) : Marked Γ N g :=
  (funext e).symm ▸ h

theorem marked_cases {G : α → Type} [∀ i, Group (G i)]
    (M : ∀ i, Label.Marking (G i)) (g : ∀ i, G i)
    {P : α → Prop} (hp : Num Γ (fun i => Image.bit (P i)))
    (yes : Marked (Γ.reindex (@Subtype.val α P)) (fun i => M i.val) (fun i => g i.val))
    (no : Marked (Γ.reindex (@Subtype.val α (fun i => ¬P i)))
      (fun i => M i.val) (fun i => g i.val)) : Marked Γ M g where
  n := Image.cases_word hp yes.n no.n
  m := Image.cases_word hp yes.m no.m
  parent := indexed_cases hp (fun i j => ((M i).layer.parent j).val) yes.parent no.parent
  active := indexed_cases hp (fun i j => Image.bit (j ∈ (M i).active)) yes.active no.active
  move := indexed_cases hp (fun i j => ((M i).points.toPerm (g i) j).val) yes.move no.move

variable {a : ℕ} (r : Rates) (aut : ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a)

theorem column (s : Chart.SeedComputer) (b : NumberComputer) (l : LetterComputer aut)
    (z : α → Chart.Job) (h : Chart.Input Γ z) {n : α → ℕ}
    (τ : ∀ i, RightAction (z i).x.P (Fin (n i)))
    (hb : ∀ i, (z i).B.group ≤ (τ i).toPerm.ker) (p : ∀ i, Fin (n i)) (hn : Num Γ n)
    (hp : Num Γ (fun i => (p i).val))
    (ht : Image.PermList Γ (fun i => (z i).x.gens.map (τ i).toPerm))
    (g : ∀ i, (z i).x.P) (hg : Scan.Table Γ (fun i => (g i).val)) :
    Marked Γ (fun i => (((z i).column r aut).correct
      (τ i) (hb i) (p i) (z i).hd).toMarking) g := by
  let P := fun i => (z i).Small a
  have hz := s.run z h
  apply marked_cases _ _ (s.test a z hz)
  · let e := @Subtype.val α P
    let v := fun i => z (e i)
    have hs : ∀ i, (v i).Small a := fun i => i.property
    have hv := hz.reindex e
    have run := b.run v hv hs (s.order a v hv hs) (fun i => τ (e i)) (fun i => hb (e i))
      (fun i => p (e i)) (fun i => g (e i)) (Word.reindex hg e)
    apply Marked.congr run
    intro i
    rw [(z i.val).selected_small r aut (hs i)]
  · let e := @Subtype.val α (fun i => ¬P i)
    let v := fun i => z (e i)
    have hs : ∀ i, ¬ (v i).Small a := fun i => i.property
    have run := l.run v (hz.reindex e) hs (fun i => τ (e i)) (fun i => hb (e i))
      (fun i => p (e i)) (hn.reindex e) (hp.reindex e) (ht.reindex e)
      (fun i => g (e i)) (Word.reindex hg e)
    apply Marked.congr run
    intro i
    rw [(z i.val).selected_large r aut (hs i)]

end GI.RAM.First.Affine.Single

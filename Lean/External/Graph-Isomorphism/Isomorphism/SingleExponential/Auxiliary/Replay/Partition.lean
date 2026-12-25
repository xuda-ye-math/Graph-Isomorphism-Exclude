module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Schreier
public import Isomorphism.SingleExponential.Auxiliary.Replay.Compare
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Archive.Visible

@[expose] public section

/-!
# Constructing the physical normalization packets

The same problem and updated forest accompany each translate. The old
tail is multiplied on the right. Every child carries the short ordered
Schreier list computed in the parent.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation Affine.Mixed
open GI.Auxiliary.SingleExponential.Recursion

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α} {x : α → Node B read}

def branch {x : Node B read} (b : Split x.frame) (t : x.frame.K) : Node B read :=
  x.change { b.seed with z := t.val * x.frame.z }

theorem partition (v : Visible E Γ x) (b : ∀ i, Split (x i).frame)
    (test : SplitMembership Γ x b) (forest : Word Γ (fun i => E.forest (x i).p (b i).forest)) :
    Word Γ (fun i => E.inspection (x i) (.inl (b i))) := by
  let l := fun i => (b i).partition.tails
  let f := fun i => localAction (x i)
  let n := fun i => (l i).length
  let y := fun z : Σ i, Fin (n i) => branch (x := x z.1) (b z.1) ((l z.1).get z.2)
  have reps := v.partition_tails b test
  have count := Atom.Probe.count (l := l) (f := fun i => f i) reps
  have tables := Atom.Probe.entries (l := l) (f := fun i => f i) reps v.degree
  have hz := tables.mul (v.tail.liftFin n) (v.degree.liftFin n)
  have children : Visible E (Γ.bindFin n) y := by
    refine ⟨v.degree.liftFin n,v.budget.liftFin n,v.data.liftFin n,forest.liftFin n,?_⟩
    apply ((Word.bit _ true).append (Word.append ((v.seed b test).liftFin n) hz)).congr
    intro z
    change _ = true :: ((Codec.permutation _).list.put
      ((b z.1).seed.l.map (action (read (x z.1).p))) ++
      (Codec.permutation _).put
        (action (read (x z.1).p) (((l z.1).get z.2).val * (x z.1).frame.z)))
    rw [map_mul]
    rfl
  have all := Archive.visible (l := l)
    (f := fun i t => E.input (.compare (branch (x := x i) (b i) t))) count children.compare
  apply (Replay.tag 0 all).congr
  intro i
  simp only [Encoding.inspection,Contract.comparisons,Split.expand,List.map_map]
  rfl

/-- These data are local to one inspection. The RAM construction above
derives all ordered split requests from just the test and the new forest. -/
structure Normalization (E : Encoding D) : Prop where
  test : ∀ {α : Type} {Γ : Context α} {x : α → Node B read}, Visible E Γ x →
    Num Γ (fun i => bit ((D.inspect (x i)).isRight = true))
  split : ∀ {α : Type} {Γ : Context α} {x : α → Node B read}, Visible E Γ x →
    ∀ b : ∀ i, Split (x i).frame, (∀ i, D.inspect (x i) = .inl (b i)) →
    SplitMembership Γ x b ∧ Word Γ (fun i => E.forest (x i).p (b i).forest)
  normal : ∀ {α : Type} {Γ : Context α} {x : α → Node B read}, Visible E Γ x →
    ∀ h : ∀ i, D.Normal (x i), (∀ i, D.inspect (x i) = .inr (h i)) →
    Word Γ (fun i => E.normal (x i) (h i))

theorem Normalization.inspector (h : Normalization E) : Inspector E := by
  intro α Γ x v
  let P := fun i => (D.inspect (x i)).isRight = true
  refine cases_word (P := P) (h.test v) ?_ ?_
  · let f := @Subtype.val α P
    have ex : ∀ i, ∃ a, D.inspect (x (f i)) = .inr a := by
      intro i
      have hi : (D.inspect (x (f i))).isRight = true := i.property
      generalize D.inspect (x (f i)) = z at *
      cases z <;> simp_all
    choose a eq using ex
    apply (Replay.tag 1 (h.normal (v.reindex f) a eq)).congr
    intro i
    rw [eq i]
    rfl
  · let f := @Subtype.val α (fun i => ¬P i)
    have ex : ∀ i, ∃ b, D.inspect (x (f i)) = .inl b := by
      intro i
      have hi : ¬(D.inspect (x (f i))).isRight = true := i.property
      generalize D.inspect (x (f i)) = z at *
      cases z <;> simp_all
    choose b eq using ex
    obtain ⟨test,forest⟩ := h.split (v.reindex f) b eq
    apply (partition (v.reindex f) b test forest).congr
    intro i
    rw [eq i]
    rfl

end GI.RAM.Auxiliary.SingleExponential.Adaptive

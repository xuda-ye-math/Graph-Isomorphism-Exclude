module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Scalar.Recover

@[expose] public section

/-!
# Constructing the exact bounded vector reply from a projective transporter
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Scalar

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic
open GI.Vector.Affine.Frame.Coordinate GI.FiniteAlgebra.Transport Digit


variable {α : Type} {Γ : Context α} {p d m : α → ℕ} [∀ i, Fact (p i).Prime]
    {P : α → Type} [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    {M : ∀ i, GI.Vector.Affine.Frame.{0,0,0} (p i) (P i) (d i)}
    {u : ∀ i, (M i).G →* Perm (m i)} {x : ∀ i, Job (M i)}


variable (h : Data Γ u x) (v : ∀ i, Descent.View (M i) (u i))
    (hs : ∀ i, (M i).action.Simple) (y : ∀ i, (M i).VectorPair)
    (hx : Word Γ (fun i => Elimination.row (M i).coords.tests (y i).source))
    (hy : Word Γ (fun i => Elimination.row (M i).coords.tests (y i).target))

include h v hx hy

theorem present (b : ∀ i, GeneratorCoset (M i).G)
    (hw : Word Γ (fun i => Solvable.reply (u i) (some (b i))))
    (hu : ∀ i, (b i).solutions ⊆ (M i).projectiveSet (y i).source (y i).target) :
    Word Γ (fun i => Solvable.reply (u i) (adjust (hs i) (y i) (some (b i))).data) := by
  let val := fun i => valid_of_subset (y i) (b i) (hu i)
  let s : α → Line := fun i =>
    ⟨d i,p i,P i,M i,m i,u i,v i,x i,y i,b i,hs i,val i⟩
  obtain ⟨hl,hr⟩ := Solvable.parts u (fun i => some (b i)) h.degree hw
  have t : Visible Γ s := ⟨h,hx,hy,hl,hr⟩
  apply t.recovered.congr
  intro i
  rw [adjust,dite_eq_left (val i)]

theorem correction (z : ∀ i, (M i).Raw) (hw : Word Γ (fun i => Solvable.reply (u i) (z i)))
    (hu : ∀ i, answers (z i) ⊆ (M i).projectiveSet (y i).source (y i).target) :
    Word Γ (fun i => Solvable.reply (u i) (adjust (hs i) (y i) (z i)).data) := by
  refine cases_word (Solvable.absent u z hw) ?_ ?_
  · apply (Word.bit _ false).congr
    intro i
    rw [i.property]
    rfl
  let β := {i // ¬ z i = none}
  let e : β → α := Subtype.val
  let b := fun i : β => (z (e i)).get (Option.isSome_iff_ne_none.mpr i.property)
  have he (i : β) : some (b i) = z (e i) := Option.some_get _
  have hb : Word (Γ.reindex e) (fun i => Solvable.reply (u (e i)) (some (b i))) :=
    (hw.reindex e).congr (fun i => congrArg (Solvable.reply _) (he i).symm)
  have hc (i : β) : (b i).solutions ⊆
      (M (e i)).projectiveSet (y (e i)).source (y (e i)).target := by
    have ht := hu (e i)
    rw [← he] at ht
    exact ht
  apply (present (h.reindex e) (fun i => v (e i)) (fun i => hs (e i))
    (fun i => y (e i)) (hx.reindex e) (hy.reindex e) b hb hc).congr
  intro i
  rw [he]

theorem finish (z : ∀ i, (M i).Raw) (hw : Word Γ (fun i => Solvable.reply (u i) (z i)))
    (hu : ∀ i, answers (z i) ⊆ (M i).projectiveSet (y i).source (y i).target)
    (hl : ∀ i b, z i = some b → b.generators.length ≤ Fintype.card (P i) ^ 2) :
    Word Γ (fun i => Solvable.reply (u i) (GI.Vector.Affine.Frame.Coordinate.finish
      (hs i) (y i) (z i))) := by
  apply (correction h v hs y hx hy z hw hu).congr
  intro i
  rw [GI.Vector.Affine.Frame.Coordinate.finish,GI.Vector.Affine.Frame.clip_eq (z i)
    (by rw [Nat.card_eq_fintype_card,← sq]; exact hl i)]

end GI.RAM.First.Quartic.Inflation.Affine.Scalar

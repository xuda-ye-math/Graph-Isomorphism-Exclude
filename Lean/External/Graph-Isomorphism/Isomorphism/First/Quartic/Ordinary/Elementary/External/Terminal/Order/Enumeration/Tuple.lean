module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Terminal.Order.Enumeration.LetterTarget
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Testing a word against a retained tuple

The only map supplied by the ambient action is the image of a retained
letter. The natural order on all the letters suffices to test the other
coordinates, including the global sign.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

open Formula Image GI.RAM.First.Quartic.LabelScheme GI.Vector.Source.Atoms Equiv

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {n : α → ℕ} {B : ∀ i, Fin 4 → Finset (Fin (n i))}

def TupleVisible (Γ : Context α) {n : α → ℕ} (B : ∀ i, Fin 4 → Finset (Fin (n i)))
    (t : ∀ i, Product (B i)) : Prop :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ y : ∀ j, RetainedLetters (B (e j)), Num Δ (fun j => (y j).2.val.val) →
    Num Δ (fun j => ((t (e j) (y j).1).val (y j).2).val.val)

variable {t : ∀ i, Product (B i)}

theorem TupleVisible.weaken (h : TupleVisible Γ B t) (inc : Inclusion Γ Δ e) :
    TupleVisible Δ (fun j => B (e j)) (fun j => t (e j)) :=
  fun inc' => h (EvaluationRAM.Header.chain inc inc')

namespace Table

variable (h : Table Γ B) (v : TupleVisible Γ B t)
include h v

theorem target (x : ∀ i, Fin (n i)) (hx : Num Γ (fun i => (x i).val)) :
    Num Γ (fun i => (letterTarget (B i) (t i) (x i)).val) := by
  let P := fun i => (keepLetter (B i) (x i)).isSome = true
  apply cases_word (P := P) (h.keep x hx)
  · let e := @Subtype.val α P
    have inc : Inclusion Γ (Γ.reindex e) e := ⟨id,fun _ _ => rfl⟩
    choose y hy using fun j : Subtype P => Option.isSome_iff_exists.mp j.property
    have hv : Num (Γ.reindex e) (fun j => (y j).2.val.val) :=
      (hx.reindex e).congr fun j => congrArg Fin.val ((keep_eq _ _ _).mp (hy j))
    change Num _ (fun j : Subtype P => (letterTarget (B j.val) (t j.val) (x j.val)).val)
    apply (v inc y hv).congr
    intro j
    rw [letterTarget,hy]
    rfl
  · change Num _ (fun j : {i // ¬P i} => (letterTarget (B j.val) (t j.val) (x j.val)).val)
    exact (hx.reindex Subtype.val).congr fun j => by
      have hn : keepLetter (B j.val) (x j.val) = none :=
        Option.not_isSome_iff_eq_none.mp j.property
      rw [letterTarget,hn]
      rfl

theorem testsTuple {f : ∀ i, Perm (Fin (n i))} (hf : Scan.Table Γ f) :
    Num Γ (fun i => bit (readsTuple (B i) (t i) (f i))) := by
  have j := Num.finIndex Γ n
  have a := (h.liftFin n).target (t := fun z => t z.1) (v.weaken (EvaluationRAM.Header.under Γ n)) Sigma.snd j
  have b := (hf.liftFin n).apply (j := Sigma.snd) j
  exact bit_and (positive h.size hf) (bit_forall h.size
    (impliesBit ((h.liftFin n).nonzero Sigma.snd j)
      ((bit_eq_num b a).congr fun _ => by rw [Fin.val_inj])))

end Table
end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Atoms

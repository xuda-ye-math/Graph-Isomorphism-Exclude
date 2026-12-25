module

public import GIMachine.Quartic.Affine.Descent.Machine
public import GIMachine.Quartic.Affine.Change.Quotient
public import GIMachine.Quartic.Affine.Change.Residual
public import GIMachine.First.Quartic.LabelStack.Layout

@[expose] public section

/-!
# Wire-level implementation of the two calls and both returns

The child generator list is not reconstructed from a newly chosen
basis. The packet uses the original quotient reply and restricts its
generators in order. Restoration multiplies on the right.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Descent

open GI.Faithful GI.Vector.Affine Formula Labels
open GI.RAM.First.Quartic.LabelStack

variable {i : ℕ} {α : Type} {Γ : Context α}

theorem Problem.read (f : α → Problem i) (h : Word Γ (fun a => (f a).input)) :
    Num Γ (fun a => (f a).N) ∧
    Data Γ (M := fun a => (f a).M) (fun a => (f a).u) (fun a => (f a).x) := by
  obtain ⟨hn,hx⟩ := readNat h
  exact ⟨hn,Data.read hx⟩

theorem call_word {s x : α → Bits} (hs : Word Γ s) (hx : Word Γ x) :
    Word Γ (fun a => (Jump.call (s a) (fresh (x a))).word) := by
  have saved := (Word.const Γ [true,true,true]).append (Listed.Pack.frame_word hs)
  exact (Word.bit Γ true).append ((Listed.Pack.frame_word saved).append
    ((Word.const Γ [true,true,true,false]).append hx))

theorem flag_word {u v : α → Bits} (h : Word Γ (fun a => pair (u a) (v a))) :
    Word Γ (fun a => flag (u a) (v a)) := by
  obtain ⟨hu,hv⟩ := readPair h
  have bit := hv.iteTop (Word.bit Γ true) (Word.bit Γ false)
  have rest : Word Γ (fun a => (v a).tail) := (hv.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  apply (bit.append (writePair hu rest)).congr
  intro a
  unfold flag
  cases (v a).headD false <;> rfl

theorem Return.expose : Transform Return.input Return.output := by
  intro α Γ f h
  have h' := ((Word.bit Γ true).append h).congr (fun a => (f a).restore)
  obtain ⟨hs,ha⟩ := readPair h'
  have hx : Word Γ (fun a => [(f a).tag] ++ (f a).saved) := hs
  obtain ⟨hb,hw⟩ := Labels.splitAt hx (Num.const _ 1)
  exact hb.append (writePair hw ha)

theorem Upper.transform : Transform (Upper.payload (i := i)) (fun w => w.action.word) := by
  intro α Γ f h
  obtain ⟨hi,hc⟩ := readPair h
  obtain ⟨hn,hd⟩ := Problem.read (fun a => (f a).z.toProblem) hi
  have hx := Change.quotient hd (fun a => (f a).C) hc
  exact call_word ((Word.bit Γ false).append h) (hn.put.append hx)

theorem Residual.transform (E : Evaluates) :
    Transform (Residual.input (i := i)) (fun w => w.action.word) := by
  intro α Γ f h
  obtain ⟨hp,hb⟩ := readPair h
  obtain ⟨hi,hc⟩ := readPair hp
  obtain ⟨hn,hd⟩ := Problem.read (fun a => (f a).z.toProblem) hi
  have hx := Change.residual_of E hd (fun a => (f a).C) hc (fun a => (f a).z.view.faithful)
    (fun a => (f a).b) (fun a => (f a).hb) hb
  have hr := (Change.parts hd (fun a => (f a).b) hb).2
  have hs := (Word.bit Γ true).append (hd.degree.put.append hr)
  exact call_word hs (hn.put.append hx)

theorem Restore.transform :
    Transform (Restore.input (i := i)) (fun r => (Jump.done r.result).word) := by
  intro α Γ f h
  obtain ⟨hc,hr⟩ := readPair h
  obtain ⟨hm,hb⟩ := readNat hc
  have hs := Solvable.shift (fun a => (f a).w.z.u)
    (fun a => (listGroup (f a).w.b.generators).subtype)
    (fun a => (f a).w.b.rep) (fun a => (f a).value.answer) hm hb hr
  exact done_word hs

end GI.RAM.First.Quartic.Inflation.Affine.Descent

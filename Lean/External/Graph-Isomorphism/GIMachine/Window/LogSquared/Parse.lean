module

public import GIMachine.Window.LogSquared.Values
public import GIMachine.Window.LogSquared.Install
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Reading the ordinary binary window packet

Only the prefix uses unary fields. The final marks are individual bits,
so separate them before indexing the two colour functions.
-/

namespace GI.Faithful.Window.HJ
open RAM Formula RAM.First

variable {α : Type} {Γ : Context α} {q : α → Task}

structure Parsed (Γ : Context α) (q : α → Task) : Prop where
  degree : Num Γ (fun a => (q a).n)
  gens : Image.PermList Γ (fun a => (q a).gens)
  shift : Scan.Table Γ (fun a => (q a).shift)
  marks : Word Γ (fun a => List.ofFn (q a).mark)

theorem parse (h : Word Γ (fun a => (q a).encode)) : Parsed Γ q := by
  have full : Word Γ (fun a => Codec.nat.put (q a).n ++
      ((Codec.permutation (q a).n).list.put (q a).gens ++
      ((Codec.permutation (q a).n).put (q a).shift ++ List.ofFn (q a).mark))) := by
    apply h.congr
    intro a
    simp only [Task.encode,List.append_assoc]
    change _ ++ ((_ ++ _) ++ _) = _
    rw [List.append_assoc]
  have hn := full.headField.congr (fun _ => field_zero _ _)
  have body := (full.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have raw : Word Γ (fun a => Codec.nat.put (q a).gens.length ++
      ((q a).gens.flatMap (Codec.permutation (q a).n).put ++
      ((Codec.permutation (q a).n).put (q a).shift ++ List.ofFn (q a).mark))) := by
    apply body.congr
    intro a
    exact List.append_assoc _ _ _
  have count := raw.headField.congr (fun _ => field_zero _ _)
  have rows := (raw.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  have width := hn.add (Num.const _ 1)
  have last : Word Γ (fun a => (Codec.permutation (q a).n).put (q a).shift ++
      List.ofFn (q a).mark) :=
    (rows.afterFields (width.mul count)).congr (fun a => Restrict.after_perms (q a).gens _ 0)
  have bits : Word Γ (fun a => List.ofFn (q a).mark) :=
    (last.afterFields width).congr (fun a => Restrict.after_perm (q a).shift _ 0)
  exact ⟨hn,(Restrict.before_word body last).congr (fun _ => Restrict.before_append _ _),
    (Restrict.before_word last bits).congr (fun _ => Restrict.before_append _ _),bits⟩

theorem mark_at {n : ℕ} (m : Fin n → Bool) (i : Fin n) :
    ((List.ofFn m).drop i.val).headD false = m i := by
  rw [List.drop_eq_getElem_cons (by simp),List.headD_cons,List.getElem_ofFn]

theorem Parsed.colour (p : Parsed Γ q) {i : ∀ a, Fin (q a).n}
    (hi : Num Γ (fun a => (i a).val)) : Num Γ (fun a => src (q a) (i a)) := by
  apply ((p.marks.drop hi).iteTop (Num.const _ 1).ones (Num.const _ 0).ones).congr
  intro a
  rw [mark_at]
  simp only [src]
  cases (q a).mark (i a) <;> rfl

theorem Parsed.lift (p : Parsed Γ q) (n : α → ℕ) :
    Parsed (Γ.bindFin n) (fun z => q z.1) :=
  ⟨p.degree.liftFin n,p.gens.liftFin n,p.shift.liftFin n,p.marks.liftFin n⟩

end GI.Faithful.Window.HJ

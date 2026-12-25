module

public import GIMachine.First.Labels.Transform
public import GIMachine.First.Image.Conditional

@[expose] public section

/-!
# Dispatch of certified word transformations

Each relation specifies only the inputs that can arise on a valid
trace. A tag selects the matching proof on the restricted context.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Labels

abbrev Rule := Bits → Bits → Prop

def Effective (E : Rule) : Prop :=
  ∀ {α : Type} {Γ : Context α} {x y : α → Bits},
    (∀ i, E (x i) (y i)) → Word Γ x → Word Γ y

universe u

def basic {ι : Type u} (x y : ι → Bits) : Rule :=
  fun a b => ∃ i, a = x i ∧ b = y i

def prepare {ι : Type u} (x y : ι → Bits) (E : Rule) : Rule :=
  fun a b => ∃ i, a = x i ∧ E (y i) b

def branch (yes no : Rule) : Rule
  | true::x, y => yes x y
  | false::x, y => no x y
  | [], _ => False

namespace Effective

variable {ι : Type u} {x y : ι → Bits} {E F : Rule}

theorem basic_rule (h : Transform x y) : Effective (basic x y) := by
  intro α Γ a b valid ha
  choose i hi hj using valid
  rw [funext hi] at ha
  rw [funext hj]
  exact h i ha

theorem before (h : Transform x y) (g : Effective E) : Effective (prepare x y E) := by
  intro α Γ a b valid ha
  choose i hi hj using valid
  rw [funext hi] at ha
  exact g hj (h i ha)

theorem choose (h : Effective E) (g : Effective F) : Effective (branch E F) := by
  intro α Γ a b valid ha
  have t : Num Γ (fun i => Image.bit ((a i).headD false = true)) := by
    apply (ha.iteTop (Num.const _ 1).ones (Num.const _ 0).ones).congr
    intro i
    change (if (a i).headD false then ones 1 else ones 0) = ones (Image.bit ((a i).headD false = true))
    by_cases he : (a i).headD false = true
    · rw [ite_eq_left he,Image.bit_true he]
    · rw [ite_eq_right he,Image.bit_false he]
  have rest : Word Γ (fun i => (a i).tail) :=
    (ha.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  refine Image.cases_word t (h ?_ (rest.reindex Subtype.val)) (g ?_ (rest.reindex Subtype.val))
  · rintro ⟨i,hi⟩
    have v := valid i
    change E (a i).tail (b i)
    cases e : a i with
    | nil => simp [e] at hi
    | cons flag x =>
      simp only [e,List.headD_cons] at hi
      rw [e,hi] at v
      exact v
  · rintro ⟨i,hi⟩
    have v := valid i
    change F (a i).tail (b i)
    cases e : a i with
    | nil => rw [e] at v; exact (show False from v).elim
    | cons flag x =>
      have hn : flag = false := by
        cases flag <;> simp_all only [List.headD_cons,not_true_eq_false]
      rw [e,hn] at v
      exact v

theorem bound (g : Effective E) :
    ∃ A b : ℕ, ∀ x y n, E x y → x.length ≤ n → y.length ≤ A*(n+1)^b := by
  let ι := {z : Bits × Bits // E z.1 z.2}
  have t : Transform (fun i : ι => i.val.1) (fun i => i.val.2) :=
    fun f h => g (fun j => (f j).property) h
  obtain ⟨_,⟨A,b,hf⟩,h⟩ := t.length
  exact ⟨A,b,fun x y n e hx => (h ⟨(x,y),e⟩ n hx).trans (hf n)⟩

end Effective

def flagged (x y : Bits) := true :: x.headD false :: pair x.tail y

theorem flagged_word {α : Type} {Γ : Context α} {x y : α → Bits}
    (hx : Word Γ x) (hy : Word Γ y) : Word Γ (fun a => flagged (x a) (y a)) := by
  have tag := hx.iteTop (Word.bit Γ true) (Word.bit Γ false)
  have rest : Word Γ (fun i => (x i).tail) :=
    (hx.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  apply ((Word.bit Γ true).append (tag.append (writePair rest hy))).congr
  intro a
  unfold flagged
  cases (x a).headD false <;> rfl

theorem bringForward {α : Type} {Γ : Context α} {x y : α → Bits}
    (h : Word Γ (fun a => pair (x a) (y a))) :
    Word Γ (fun a => (y a).headD false :: pair (x a) (y a).tail) := by
  obtain ⟨hx,hy⟩ := readPair h
  have tag := hy.iteTop (Word.bit Γ true) (Word.bit Γ false)
  have rest : Word Γ (fun i => (y i).tail) :=
    (hy.drop (Num.const _ 1)).congr (fun _ => List.drop_one)
  apply (tag.append (writePair hx rest)).congr
  intro a
  cases (y a).headD false <;> rfl

end GI.Quartic.OrdinaryRAM.Regular.Layers.Affine.Build

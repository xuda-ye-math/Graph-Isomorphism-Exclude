module

public import GIReduce.Bound.Height.AlignedTables.Quartic.Common.Effective.Width
public import GIMachine.Quartic.Aligned.Common.Fields
public import GIMachine.First.Restrict.Single
public import GIMachine.First.Image.Lists

@[expose] public section

/-!
# Input to the common comparison machine

For each row the residual slot lists the images of the selected
homogeneous residual generators under that row's cut. All permutations
in these lists use the original marked degree. A disabled row has an
empty list. The owner vector uses zero-based natural numbers.

The two cosets and the common generators use the faithful sum of the
top and marked actions. A representative precedes each generator list.
-/

namespace GI.RAM.Quartic.Aligned.Common

open Formula First First.Image GI.Faithful.Linked.CommonData

noncomputable def owners (J : Job) :=
  (Codec.nat.vector J.n).put (fun p => (J.owner p).val)

noncomputable def supports (J : Job) :=
  Common.fields (List.ofFn fun i => (Codec.permutation J.n).list.put (J.residual i))

noncomputable def slots (J : Job) : List Bits :=
  [Codec.nat.put J.s,Codec.nat.put J.n,Codec.nat.put J.k,
   (Codec.permutation J.width).list.put J.source,owners J,supports J,
   (Codec.permutation J.width).put J.left.rep,(Codec.permutation J.width).list.put J.left.generators,
   (Codec.permutation J.width).put J.right.rep,(Codec.permutation J.width).list.put J.right.generators]

noncomputable def input (J : Job) := Common.fields (slots J)

variable {α : Type} {Γ : Context α} {z : α → Job}

def Data (Γ : Context α) (z : α → Job) : Prop := Word Γ (fun a => input (z a))

theorem nat_num {n : α → ℕ} (h : Word Γ (fun a => Codec.nat.put (n a))) : Num Γ n :=
  h.headField.congr fun _ => by rw [← List.append_nil (Codec.nat.put _),field_zero]

namespace Data

variable (h : Data Γ z)

include h

theorem liftFin (m : α → ℕ) : Data (Γ.bindFin m) (fun b => z b.1) :=
  Word.liftFin h m

theorem slot (i : ℕ) (hi : i < 10) :
    Word Γ (fun a => (slots (z a))[i]'hi) :=
  Fields.indexed (l := fun a => slots (z a)) h (Num.const _ i) (fun _ => hi)

theorem s : Num Γ (fun a => (z a).s) := nat_num (h.slot 0 (by decide))
theorem n : Num Γ (fun a => (z a).n) := nat_num (h.slot 1 (by decide))
theorem k : Num Γ (fun a => (z a).k) := nat_num (h.slot 2 (by decide))
theorem width : Num Γ (fun a => (z a).width) := h.s.add h.n

theorem source : PermList Γ (fun a => (z a).source) := h.slot 3 (by decide)

theorem owner (p : ∀ a, Fin (z a).n) (hp : Num Γ (fun a => (p a).val)) :
    Num Γ (fun a => ((z a).owner (p a)).val) :=
  ((h.slot 4 (by decide)).field (hp.add (Num.const _ 1))).congr
    fun a => field_vector (fun i => ((z a).owner i).val) (p a)

theorem residual (i : ∀ a, Fin (z a).k) (hi : Num Γ (fun a => (i a).val)) :
    PermList Γ (fun a => (z a).residual (i a)) := by
  let l := fun a => List.ofFn fun j => (Codec.permutation (z a).n).list.put ((z a).residual j)
  have hb : ∀ a, (i a).val < (l a).length := by
    intro a
    rw [show l a = _ from rfl,List.length_ofFn]
    exact (i a).isLt
  apply (Fields.indexed (l := l) (h.slot 5 (by decide)) hi hb).congr
  intro a
  simp [l]

theorem left : Scan.Table Γ (fun a => (z a).left.rep) := h.slot 6 (by decide)
theorem first : PermList Γ (fun a => (z a).left.generators) := h.slot 7 (by decide)
theorem right : Scan.Table Γ (fun a => (z a).right.rep) := h.slot 8 (by decide)
theorem second : PermList Γ (fun a => (z a).right.generators) := h.slot 9 (by decide)

end Data
end GI.RAM.Quartic.Aligned.Common

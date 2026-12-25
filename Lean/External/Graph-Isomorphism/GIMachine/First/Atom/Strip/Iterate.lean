module

public import GIMachine.First.Atom.Strip.Bounded

@[expose] public section

/-!
# Bounded iteration with a finite index

A unary marker precedes the current state. Each active step receives
both the decoded state and a valid index. Outside the specified range,
the state is frozen and the marker continues to advance.
-/

namespace GI.RAM.Formula

variable {α β : Type} {Γ : Context α} {Δ : Context β} {N B : α → ℕ} {v : α → ℕ → Bits}

private theorem stepAt
    (hstep : Word ((Γ.bindFin N).adjoin (fun z => v z.1 z.2.val))
      (fun z => v z.1 (z.2.val+1)))
    (f : β → α) (port : Γ.Key → Δ.Key) (hp : ∀ k x, Δ.val (port k) x = Γ.val k (f x))
    {i : β → ℕ} (hi : Num Δ i) (h : ∀ x, i x < N (f x))
    (hw : Word Δ (fun x => v (f x) (i x))) :
    Word Δ (fun x => v (f x) (i x + 1)) := by
  have idx := (hi.add (Num.const _ 1)).ones
  apply idx.letWord
  apply (show Word (Δ.adjoin (fun x => ones (i x+1))) (fun x => v (f x) (i x)) from
    hw.pull id some (fun _ _ => rfl)).letWord
  apply hstep.pull (Δ := (Δ.adjoin (fun x => ones (i x+1))).adjoin (fun x => v (f x) (i x)))
    (fun x => ⟨f x,⟨i x,h x⟩⟩) (Option.map (Option.map port))
  rintro (_ | (_ | k)) x
  · rfl
  · rfl
  · exact hp k x

private def marked (v : α → ℕ → Bits) (N : α → ℕ) (x : α) (i : ℕ) :=
  Codec.nat.put i ++ v x (min i (N x))

private theorem marked_step (hn : Num Γ N)
    (hstep : Word ((Γ.bindFin N).adjoin (fun z => v z.1 z.2.val))
      (fun z => v z.1 (z.2.val+1))) :
    Word ((Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => marked v N z.1 z.2))
      (fun z => marked v N z.1 (z.2+1)) := by
  let C := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => marked v N z.1 z.2)
  have a : Word C (fun z => marked v N z.1 z.2) := Word.input C none
  have idx : Num C (fun z => z.2) := a.headField.congr (fun _ => field_zero _ _)
  have lim : Num C (fun z => N z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have data : Word C (fun z => v z.1 (min z.2 (N z.1))) :=
    (a.afterFields (Num.const _ 1)).congr (fun _ => First.Restrict.after_one _ _)
  let T := {z : α × ℕ // z.2 < N z.1}
  let D := C.reindex (fun z : T => z.val)
  have curr : Word D (fun z => v z.val.1 z.val.2) :=
    (data.reindex (fun z : T => z.val)).congr (fun z =>
      congrArg (v z.val.1) (min_eq_left z.property.le))
  have next : Word D (fun z => v z.val.1 (z.val.2+1)) :=
    stepAt hstep (fun z : T => z.val.1) some (fun _ _ => rfl)
      (idx.reindex (fun z : T => z.val)) (fun z => z.property) curr
  have update := Word.whenLt idx lim (f := fun z => v z.1 (z.2+1)) next data
  apply ((idx.add (Num.const _ 1)).put.append update).congr
  intro z
  rw [marked]
  split
  · rename_i h
    rw [min_eq_left h]
  · rename_i h
    rw [min_eq_right (by omega : N z.1 ≤ z.2),min_eq_right (by omega : N z.1 ≤ z.2+1)]

theorem Word.iterateFin (h0 : Word Γ (fun x => v x 0)) (hn : Num Γ N)
    (hstep : Word ((Γ.bindFin N).adjoin (fun z => v z.1 z.2.val))
      (fun z => v z.1 (z.2.val+1)))
    (hb : Num Γ B) (small : ∀ x i, i ≤ N x → (v x i).length ≤ B x) :
    Word Γ (fun x => v x (N x)) := by
  have first : Word Γ (fun x => marked v N x 0) :=
    ((Word.const Γ (Codec.nat.put 0)).append h0).congr (fun x => by simp [marked])
  have bound := (hn.add (Num.const _ 1)).add hb
  have loop := Word.iterate (v := marked v N) first hn (marked_step hn hstep) bound (by
    intro x i hi
    rw [marked,List.length_append,Codec.nat_length,min_eq_left hi]
    exact Nat.add_le_add (Nat.add_le_add_right hi 1) (small x i hi))
  exact (loop.afterFields (Num.const _ 1)).congr (fun x => by
    rw [marked,First.Restrict.after_one,min_self])

end GI.RAM.Formula

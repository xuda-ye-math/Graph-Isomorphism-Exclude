module

public import Isomorphism.First.Alternative.Labels.Table
public import GIMachine.First.Restrict.Suffix

@[expose] public section

/-!
# Increasing scans with a bounded accumulator

The loop state is the current position followed by the encoded
accumulator. Scanning twice gives the product order used by the
canonical block refinement.
-/

namespace GI.RAM.FrameTable.Labels

open Formula

def position {n : ℕ} (hn : 0 < n) (i : ℕ) : Fin n :=
  ⟨if i < n then i else 0,by split <;> omega⟩

theorem order {n : ℕ} (hn : 0 < n) :
    (List.range n).map (position hn) = List.finRange n := by
  apply List.ext_getElem (by simp)
  intro i hi _
  have hi' : i < n := by simpa using hi
  apply Fin.ext
  simp [position,hi']

def walk {Y : Type} {n : ℕ} (hn : 0 < n) (f : Y → Fin n → Y) (u : Y) (k : ℕ) :=
  ((List.range k).map (position hn)).foldl f u

theorem walk_succ {Y : Type} {n : ℕ} (hn : 0 < n) (f : Y → Fin n → Y) (u : Y) (k : ℕ) :
    walk hn f u (k+1) = f (walk hn f u k) (position hn k) := by
  rw [walk,List.range_succ,List.map_append,List.foldl_append,List.map_singleton,
    List.foldl_cons,List.foldl_nil,walk]

theorem product_fold {X Y : Type} (l t : List X) (f : Y → X × X → Y) (u : Y) :
    (l.product t).foldl f u =
      l.foldl (fun r x => t.foldl (fun s y => f s (x,y)) r) u := by
  induction l generalizing u with
  | nil => rfl
  | cons x l ih =>
    change (t.map (fun y => (x,y)) ++ l.product t).foldl f u = _
    rw [List.foldl_append,ih,List.foldl_map,List.foldl_cons]

variable {α : Type} {Γ : Context α} {n b : α → ℕ} {Y : α → Type}

theorem foldFin (hn : Num Γ n) (hp : ∀ a, 0 < n a)
    (enc : ∀ a, Y a → Bits) (f : ∀ a, Y a → Fin (n a) → Y a) (u : ∀ a, Y a)
    (hb : Num Γ b) (small : ∀ a y, (enc a y).length ≤ b a)
    (init : Word Γ (fun a => enc a (u a)))
    (step : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ (v : ∀ z, Y (e z)) (i : ∀ z, Fin (n (e z))),
      Word Δ (fun z => enc (e z) (v z)) → Num Δ (fun z => (i z).val) →
      Word Δ (fun z => enc (e z) (f (e z) (v z) (i z)))) :
    Word Γ (fun a => enc a ((List.finRange (n a)).foldl (f a) (u a))) := by
  let acc := fun a => walk (hp a) (f a) (u a)
  let v := fun a k => Codec.nat.put k ++ enc a (acc a k)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have base : Word Γ (fun a => v a 0) := (Num.const Γ 0).put.append init
  have next : Word Δ (fun z => v z.1 (z.2+1)) := by
    let e : Inclusion Γ Δ Prod.fst := ⟨some,fun _ _ => rfl⟩
    have state : Word Δ (fun z => v z.1 z.2) := Word.input Δ none
    have k : Num Δ Prod.snd := state.headField.congr fun _ => field_zero _ _
    have hacc := (state.afterFields (Num.const _ 1)).congr
      (g := fun z => enc z.1 (acc z.1 z.2)) (fun _ => First.Restrict.after_one _ _)
    have hi := k.iteLt (hn.weaken e) k (Num.const Δ 0)
    have hs := step Prod.fst e (fun z => acc z.1 z.2) (fun z => position (hp z.1) z.2) hacc hi
    apply ((k.add (Num.const Δ 1)).put.append hs).congr
    intro z
    simp only [v,acc,walk_succ]
  have bound := (hn.add (Num.const _ 1)).add hb
  have run := Word.iterate (v := v) base hn next bound (by
    intro a k hk
    simp only [v,List.length_append,Codec.nat_length]
    exact Nat.add_le_add (Nat.add_le_add_right hk 1) (small _ _))
  apply (run.afterFields (Num.const _ 1)).congr
  intro a
  simp only [v,First.Restrict.after_one,acc,walk,order]

end GI.RAM.FrameTable.Labels

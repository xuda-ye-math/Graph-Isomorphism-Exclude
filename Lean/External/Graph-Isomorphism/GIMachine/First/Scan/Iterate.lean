module

public import GIMachine.First.Scan.Prune

@[expose] public section

/-!
# Compiling the capped iteration

An absent option records overflow. A stable list repeats unchanged for
all remaining rounds. Thus a fixed number of iterations suffices and no
intermediate state stores more than the cap of paired permutations.
-/

namespace GI.RAM.First.Scan

open Formula Tables

variable {s q : ℕ}

def width (s q : ℕ) := (s+1)^2 + (q+1)^2

def bound (s q cap : ℕ) := cap+2 + cap*width s q

theorem pair_bound (r : Pair s q) :
    ((Packet.columnCodec s q).put r).length ≤ width s q := by
  change ((Codec.permutation s).put r.1 ++ (Codec.permutation q).put r.2).length ≤ _
  rw [List.length_append]
  exact Nat.add_le_add (Size.permutation le_rfl _) (Size.permutation le_rfl _)

theorem batch_bound (xs : Columns s q) :
    ((Packet.columnCodec s q).list.put xs).length ≤ xs.length+1+xs.length*width s q :=
  (Packet.columnCodec s q).list_length_le xs _ (fun r _ => pair_bound r)

theorem state_bound (gs : Columns s q) (cap n : ℕ) :
    ((Packet.columnCodec s q).list.option.put (state gs cap n)).length ≤ bound s q cap := by
  have h := state_length gs cap n
  unfold bound
  cases he : state gs cap n with
  | none => change 1 ≤ _; omega
  | some xs =>
    rw [he] at h
    change xs.length ≤ cap at h
    change (true :: (Packet.columnCodec s q).list.put xs).length ≤ _
    rw [List.length_cons]
    have := batch_bound xs
    have := Nat.mul_le_mul_right (width s q) h
    omega

variable {α : Type} {Γ : Context α} {p x c : α → ℕ}
    {gs : (a : α) → Columns (p a) (x a)} {ys : (a : α) → Option (Columns (p a) (x a))}

def Optional (Γ : Context α) {p x : α → ℕ}
    (l : (a : α) → Option (Columns (p a) (x a))) :=
  Word Γ (fun a => (Packet.columnCodec (p a) (x a)).list.option.put (l a))

theorem bound_num (hp : Num Γ p) (hx : Num Γ x) (hc : Num Γ c) :
    Num Γ (fun a => bound (p a) (x a) (c a)) := by
  have s := hp.add (Num.const _ 1)
  have q := hx.add (Num.const _ 1)
  apply ((hc.add (Num.const _ 2)).add (hc.mul ((s.mul s).add (q.mul q)))).congr
  intro a
  rw [bound, width, pow_two, pow_two]

theorem optional_seed (hp : Num Γ p) (hx : Num Γ x) (hc : Num Γ c) :
    Optional Γ (fun a => seed (p a) (x a) (c a)) := by
  have y := (Word.bit Γ true).append ((Num.const Γ 1).put.append (Record.identity hp hx).word)
  apply (Word.iteEq hc (Num.const Γ 0) (Word.bit Γ false) y).congr
  intro a
  dsimp only
  rw [seed]
  split
  · rfl
  · change _ = true :: (Codec.nat.put 1 ++
      ((Packet.columnCodec (p a) (x a)).put 1 ++ []))
    rw [List.append_nil]
    rfl

theorem Optional.batch (h : Optional Γ ys) : Batch Γ (fun a => (ys a).getD []) := by
  apply (Word.iteTop h (Word.drop h (Num.const _ 1)) (Word.bit _ false)).congr
  intro a
  dsimp only
  cases ys a <;> rfl

theorem optional_step (hp : Num Γ p) (hx : Num Γ x) (hc : Num Γ c) (hg : Batch Γ gs)
    (h : Optional Γ ys) : Optional Γ (fun a => step (gs a) (c a) (ys a)) := by
  have old := h.batch
  have new := (old.expanded hg hp hx).pruned hp hx
  have test := Word.iteLe new.count hc ((Word.bit Γ true).append new) (Word.bit Γ false)
  have run := Word.iteLe new.count old.count h test
  apply (Word.iteTop h run (Word.bit Γ false)).congr
  intro a
  dsimp only
  cases ys a with
  | none => rfl
  | some xs =>
    rw [ite_eq_left (show ((Packet.columnCodec (p a) (x a)).list.option.put (some xs)).headD false = true from rfl)]
    simp only [step, Option.getD_some]
    simp only [apply_ite (Packet.columnCodec (p a) (x a)).list.option.put]
    rfl

theorem optional_result (hp : Num Γ p) (hx : Num Γ x) (hc : Num Γ c) (hg : Batch Γ gs) :
    Optional Γ (fun a => state (gs a) (c a) (c a)) := by
  let v := fun a n => (Packet.columnCodec (p a) (x a)).list.option.put (state (gs a) (c a) n)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  refine Word.iterate (v := v) (optional_seed hp hx hc) hc ?_ (bound_num hp hx hc)
    (fun a n _ => state_bound (gs a) (c a) n)
  have h₁ : Num Δ (fun z => p z.1) := hp.pull Prod.fst some (fun _ _ => rfl)
  have h₂ : Num Δ (fun z => x z.1) := hx.pull Prod.fst some (fun _ _ => rfl)
  have h₃ : Num Δ (fun z => c z.1) := hc.pull Prod.fst some (fun _ _ => rfl)
  have h₄ : Batch Δ (fun z => gs z.1) := Word.pull hg Prod.fst some (fun _ _ => rfl)
  have h₅ : Optional Δ (fun z => state (gs z.1) (c z.1) z.2) := Word.input Δ none
  apply Word.congr (optional_step h₁ h₂ h₃ h₄ h₅)
  intro z
  simp only [v, state, Function.iterate_succ_apply']

end GI.RAM.First.Scan

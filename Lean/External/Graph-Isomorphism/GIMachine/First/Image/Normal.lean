module

public import GIMachine.First.Image.Operations

@[expose] public section

/-!
# Exact visible generators of normal closures

Every pass agrees with sifting on the abstract faithful domain, including
the order of the compressed list. The iteration counter is the square of
the domain size, and all retained lists satisfy the same square bound.
-/

noncomputable section

namespace GI.RAM.First.Image

open Formula
open GI.Faithful (Perm)

variable {b : ℕ}

def passes (ambient xs : List (Perm b)) : ℕ → List (Perm b)
  | 0 => compressGenerators xs
  | k+1 => compressGenerators (NormalList.expand ambient (passes ambient xs k))

def normal (ambient xs : List (Perm b)) := passes ambient xs (b*b)

theorem passes_length (ambient xs : List (Perm b)) (k : ℕ) :
    (passes ambient xs k).length ≤ b*b := by
  have h (l : List (Perm b)) : (compressGenerators l).length ≤ b*b := by
    simpa only [Nat.card_fin] using compressGenerators_length (MonoidHom.id (Perm b))
      Function.injective_id l
  cases k <;> rw [passes] <;> apply h

def capacity (b : ℕ) := b*b+1+b*b*((b+1)*(b+1))

theorem passes_bound (ambient xs : List (Perm b)) (k : ℕ) :
    ((Codec.permutation b).list.put (passes ambient xs k)).length ≤ capacity b := by
  have h := passes_length ambient xs k
  apply ((Codec.permutation b).list_length_le _ ((b+1)*(b+1)) (fun g _ => ?_)).trans
  · exact Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h)
  · rw [← pow_two]
    exact Tables.Size.permutation le_rfl g

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]

omit [DecidableEq G] in
theorem expand_map (f : G →* Perm b) (ambient xs : List G) :
    (NormalList.expand ambient xs).map f = NormalList.expand (ambient.map f) (xs.map f) := by
  simp only [NormalList.expand, Sift.letters, List.map_append, List.flatMap_append,
    List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, map_inv, map_mul]

theorem passes_map (ρ : RightAction G X) (hρ : Function.Injective ρ.toPerm)
    (points : List X) (hp : ∀ x, x ∈ points) (f : G →* Perm b) (hf : Function.Injective f)
    (ambient xs : List G) (k : ℕ) :
    (NormalList.stages ρ points ambient xs k).map f = passes (ambient.map f) (xs.map f) k := by
  have e (l : List G) : (compressWith (Sift.fastMember ρ points) l).map f =
      compressGenerators (l.map f) :=
    (Window.compress_map f hf (Sift.fastMember_correct ρ hρ points hp) groupMember_spec l).symm
  induction k with
  | zero => rw [NormalList.stages, passes, e]
  | succ k ih => rw [NormalList.stages, passes, e, expand_map, ih]

theorem normal_map (ρ : RightAction G X) (hρ : Function.Injective ρ.toPerm)
    (points : List X) (hp : ∀ x, x ∈ points) (f : G →* Perm b) (hf : Function.Injective f)
    (hb : Fintype.card X = b) (ambient xs : List G) :
    (NormalList.compute ρ points ambient xs).map f = normal (ambient.map f) (xs.map f) := by
  rw [NormalList.compute, passes_map ρ hρ points hp f hf, hb, normal]

variable {α : Type} {Γ : Context α} {n : α → ℕ}
    {xs ys : (a : α) → List (Perm (n a))}

theorem PermList.normal (h : PermList Γ xs) (hy : PermList Γ ys) (hn : Num Γ n) :
    PermList Γ (fun a => Image.normal (xs a) (ys a)) := by
  let v := fun a i => (Codec.permutation (n a)).list.put (passes (xs a) (ys a) i)
  let Δ := (Γ.reindex (@Prod.fst α ℕ)).adjoin (fun z => v z.1 z.2)
  have step : PermList Δ (fun z => passes (xs z.1) (ys z.1) z.2) := Word.input Δ none
  have hx : PermList Δ (fun z => xs z.1) := Word.pull h Prod.fst some (fun _ _ => rfl)
  have hm : Num Δ (fun z => n z.1) := hn.pull Prod.fst some (fun _ _ => rfl)
  have q := hn.mul hn
  have w := hn.add (Num.const _ 1)
  have size := (q.add (Num.const _ 1)).add (q.mul (w.mul w))
  exact Word.iterate (v := v) (hy.compressed hn) q ((hx.expand step hm).compressed hm) size
    (fun a i _ => passes_bound (xs a) (ys a) i)

end GI.RAM.First.Image

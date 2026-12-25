module

public import GIMachine.Quartic.Elimination.Span

@[expose] public section

/-!
# Observing a linear group action on generators

The input for each listed group element is one matrix of images of
the source generators. No basis change, multiplication table or
enumeration of the group is required.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {G : α → Type} [∀ i, Group (G i)]

structure Actions (Γ : Context α) (ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i))
    (a : ∀ i, Coordinates (ZMod (p i)) (V i)) (s : ∀ i, List (G i)) : Prop where
  prime : Num Γ p
  width : Num Γ (fun i => (a i).tests.length)
  generators : Word Γ (fun i => rows (a i).tests (a i).gens)
  size : Num Γ (fun i => (s i).length)
  images : Word (Γ.bindFin fun i => (s i).length)
    (fun z => rows (a z.1).tests ((a z.1).gens.map ((ρ z.1).act ((s z.1).get z.2))))

namespace Actions

variable {ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)} {s : ∀ i, List (G i)}
    (h : Actions Γ ρ a s)

include h

theorem pull {β : Type} {Δ : Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ k z, Δ.val (r k) z = Γ.val k (e z)) :
    Actions Δ (fun z => ρ (e z)) (fun z => a (e z)) (fun z => s (e z)) := by
  refine ⟨h.prime.pull e r he,h.width.pull e r he,h.generators.pull e r he,h.size.pull e r he,?_⟩
  apply h.images.pull (Δ := Δ.bindFin fun z => (s (e z)).length)
    (fun z => ⟨e z.1,z.2⟩) (Option.map r)
  rintro (_ | k) z
  · rfl
  · exact he k z.1

theorem liftFin (n : α → ℕ) :
    Actions (Γ.bindFin n) (fun z => ρ z.1) (fun z => a z.1) (fun z => s z.1) :=
  h.pull Sigma.fst some fun _ _ => rfl

theorem action_at (i : ∀ j, Fin (a j).gens.length) (hi : Num Γ (fun j => (i j).val)) :
    Word (Γ.bindFin fun j => (s j).length)
      (fun z => row (a z.1).tests ((ρ z.1).act ((s z.1).get z.2) ((a z.1).gens.get (i z.1)))) := by
  let m := fun j => (s j).length
  let f := fun z : Σ j, Fin (m j) => (ρ z.1).act ((s z.1).get z.2)
  let k := fun z => (i z.1).cast (List.length_map (f z)).symm
  have out := row_at (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
    (cs := fun z => (a z.1).tests) (xs := fun z => (a z.1).gens.map (f z))
    (i := k) (h.width.liftFin m) h.images (hi.liftFin m)
  exact out.congr fun z => by simp only [k,f,List.get_eq_getElem,Fin.val_cast,List.getElem_map]

theorem deviations (i : ∀ j, Fin (a j).gens.length) (hi : Num Γ (fun j => (i j).val)) :
    Word (Γ.bindFin fun j => (s j).length)
      (fun z => row (a z.1).tests ((ρ z.1).act ((s z.1).get z.2)
        ((a z.1).gens.get (i z.1)) - (a z.1).gens.get (i z.1))) := by
  let m := fun j => (s j).length
  have original := row_at h.width h.generators (i := i) hi
  exact sub_row (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
    (ds := fun z => (a z.1).tests) (h.prime.liftFin m) (h.action_at i hi) (original.liftFin m)

end Actions

end GI.RAM.Quartic.Elimination

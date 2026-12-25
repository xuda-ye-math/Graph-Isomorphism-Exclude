module

public import GIMachine.Quartic.Elimination.Actions
public import GIMachine.Quartic.Elimination.Restricted

@[expose] public section

/-!
# Fixed directions modulo a represented subspace

For each source row the program computes all generator deviations,
reduces them modulo the current row list and concatenates the resulting
coordinates. The joint kernel gives the exact fixed-direction table.
-/

namespace GI.RAM.Quartic.Elimination

open GI.FiniteAlgebra

open GI.FiniteAlgebra.Transport

section

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    {G : Type} [Group G] (ρ : LinearRight (ZMod p) G V) (a : Coordinates (ZMod p) V)
    (s : List G) (rs : List V)

theorem fixed_vector (v : V) :
    Coeff.vector (fixedTests ρ a s rs) (fun f => f v) =
      Codec.nat.put (s.length * a.tests.length) ++
        s.flatMap (fun g => fields (values a.tests (testFixed ρ a rs g v))) := by
  rw [Coeff.vector_eq,fixedTests_length]
  apply congrArg (fun w => Codec.nat.put (s.length * a.tests.length) ++ w)
  induction s with
  | nil => rfl
  | cons g s ih =>
    simp only [fixedTests,List.flatMap_cons,List.map_append,fields,List.flatMap_append,
      List.map_map] at ih ⊢
    rw [ih]
    rfl

theorem fixed_linear :
    ∀ f ∈ fixedTests ρ a s rs, LinearOnSpace ⊤ f := by
  intro f hf
  obtain ⟨g,_,hg⟩ := List.mem_flatMap.mp hf
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hg
  exact linearOnSpace_of_linearMap _ _

end

namespace Actions

open Formula

variable {α : Type} {Γ : Context α} {p : α → ℕ} [∀ a, Fact (p a).Prime]
    {V : α → Type} [∀ a, AddCommGroup (V a)] [∀ a, Module (ZMod (p a)) (V a)]
    {G : α → Type} [∀ i, Group (G i)]
    {ρ : ∀ i, LinearRight (ZMod (p i)) (G i) (V i)}
    {a : ∀ i, Coordinates (ZMod (p i)) (V i)} {s : ∀ i, List (G i)}
    (h : Actions Γ ρ a s) (rs : ∀ i, List (V i))
    (hr : Word Γ (fun i => rows (a i).tests (rs i)))

include h hr

theorem fixed_at (i : ∀ j, Fin (a j).gens.length) (hi : Num Γ (fun j => (i j).val)) :
    Word Γ (fun j => Coeff.vector (fixedTests (ρ j) (a j) (s j) (rs j))
      (fun f => f ((a j).gens.get (i j)))) := by
  let m := fun j => (s j).length
  let v := fun j => (a j).gens.get (i j)
  let x := fun j g => testFixed (ρ j) (a j) (rs j) g (v j)
  have red : Word (Γ.bindFin m)
      (fun z => row (a z.1).tests (x z.1 ((s z.1).get z.2))) :=
    reduceRows (Γ := Γ.bindFin m) (p := fun z => p z.1) (V := fun z => V z.1)
      (fun z => (a z.1).tests) (fun z => rs z.1)
      (fun z => (ρ z.1).act ((s z.1).get z.2) (v z.1) - v z.1)
      (h.prime.liftFin m) (h.width.liftFin m) (hr.liftFin m) (h.deviations i hi)
  have body := First.Restrict.flatMap_word (l := s)
    (f := fun j g => fields (values (a j).tests (x j g))) h.size
    ((red.afterFields (Num.const _ 1)).congr fun _ => First.Restrict.after_one _ _)
  exact ((h.size.mul h.width).put.append body).congr fun _ => (fixed_vector ..).symm

theorem fixed_table :
    Word Γ (fun i => Coeff.matrix (a i).gens (fixedTests (ρ i) (a i) (s i) (rs i))
      (fun v f => f v)) := by
  let n := fun i => (a i).gens.length
  apply Coeff.write_matrix (count h.generators)
  exact (h.liftFin n).fixed_at (fun z => rs z.1) (hr.liftFin n) Sigma.snd (Num.finIndex Γ n)

theorem fixed :
    Word Γ (fun i => rows (a i).tests (fixedRows (ρ i) (a i) (s i) (rs i))) :=
  kernel_on (fun i => fixedTests (ρ i) (a i) (s i) (rs i))
    (fun i => (a i).tests) (fun i => (a i).gens) (fun _ => ⊤)
    (fun i => fixed_linear (ρ i) (a i) (s i) (rs i)) (fun _ => le_top) h.prime
    ((h.size.mul h.width).congr fun _ => (fixedTests_length ..).symm)
    h.width (h.fixed_table rs hr) h.generators

end Actions

end GI.RAM.Quartic.Elimination

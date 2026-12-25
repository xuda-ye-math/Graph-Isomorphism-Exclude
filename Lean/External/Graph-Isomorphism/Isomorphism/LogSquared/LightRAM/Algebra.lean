module

public import Isomorphism.LogSquared.LightRAM.Converted
public import Isomorphism.SingleExponential.Auxiliary.Tests

@[expose] public section

/-! # Recover coefficient multiplication from the columns on endomorphisms -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Faithful GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.RAM.Auxiliary.SingleExponential GI.RAM.ShortRead

namespace Pure

variable {α : Type} {Γ : Context α}
    {j : α → GI.RAM.Auxiliary.SingleExponential.Job}

def Coeff (Γ : Context α) (j : α → GI.RAM.Auxiliary.SingleExponential.Job) :=
  ∀ {β : Type} {Δ : Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ (r : ∀ i, Fin (j (e i)).q.m) (s : ∀ i, Fin (j (e i)).q.n),
      Num Δ (fun i => (r i).val) → Num Δ (fun i => (s i).val) →
        Word Δ (fun i => (j (e i)).row ((j (e i)).coefficient (r i) (s i)))

theorem atGen {p n : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V] [Module (ZMod p) V]
    (d : Basis (Fin n) (ZMod p) V) (k : Fin (Coordinates.fromBasis d).gens.length)
    (e : (Coordinates.fromBasis d).gens.length = n) :
    (Coordinates.fromBasis d).gens.get k = d (Fin.cast e k) := by
  rw [List.get_eq_getElem]
  simp [Coordinates.fromBasis]
  rfl

theorem atBasis (h : Coeff Γ j) :
    let c := fun i => Coordinates.fromBasis (j i).q.b
    let a := fun i => Coordinates.fromBasis (j i).a
    let m := fun i => (a i).gens.length
    let n := fun i => (c i).gens.length
    Word ((Γ.bindFin m).bindFin fun z => n z.1) (fun z =>
      (j z.1.1).row ((j z.1.1).rep ((a z.1.1).gens.get z.1.2) ((c z.1.1).gens.get z.2))) := by
  intro c a m n
  let d := fun z : Σ i, Fin (m i) => n z.1
  let Δ := (Γ.bindFin m).bindFin d
  have inc : Inclusion Γ Δ (fun z => z.1.1) := ⟨some ∘ some,fun _ _ => rfl⟩
  have r (i : α) : m i = (j i).q.m := by simp [m,a,Coordinates.fromBasis]
  have s (i : α) : n i = (j i).q.n := by simp [n,c,Coordinates.fromBasis]
  apply (h inc (fun z => Fin.cast (r z.1.1) z.1.2) (fun z => Fin.cast (s z.1.1) z.2)
    ((Num.finIndex Γ m).liftFin d) (Num.finIndex (Γ.bindFin m) d)).congr
  intro z
  dsimp only [a,c]
  rw [atGen _ _ (r z.1.1),atGen _ _ (s z.1.1)]
  rfl

set_option maxHeartbeats 2000000 in
theorem algebra (hp : Num Γ (fun i => (j i).p)) (hm : Num Γ (fun i => (j i).q.m))
    (hn : Num Γ (fun i => (j i).q.n))
    (hf : ∀ i, Function.Injective (j i).rep) (h : Coeff Γ j) :
    Nonunit.Visible Γ (fun i => (j i).a) := by
  let _ : ∀ i, FiniteDimensional (ZMod (j i).p) (j i).V :=
    fun i => Module.Finite.of_basis (j i).q.b
  let c := fun i => Coordinates.fromBasis (j i).q.b
  let a := fun i => Coordinates.fromBasis (j i).a
  let m := fun i => (a i).gens.length
  let n := fun i => (c i).gens.length
  have h₁ := Nonunit.basis_width (fun i => (j i).q.b) hn
  have h₂ := Nonunit.basis_rows (fun i => (j i).q.b) hp hn
  refine Span.algebra (p := fun i => (j i).p) (V := fun i => (j i).V)
    (A := fun i => (j i).Cᵐᵒᵖ) c (fun i => (j i).a) (fun i => (j i).rep) hp hm h₁ h₂ ?_ hf
  have countM : Num Γ m := hm.congr fun _ => by
    simp only [m,a,Coordinates.fromBasis,List.length_map,List.length_finRange]
  have countN : Num Γ n := hn.congr fun _ => by
    simp only [n,c,Coordinates.fromBasis,List.length_map,List.length_finRange]
  refine Elimination.map_rows (p := fun i => (j i).p) (V := fun i => End (ZMod (j i).p) (j i).V)
    (l := fun i => (a i).gens)
    (cs := fun i => (c i).endomorphisms.tests) (fun i => ⇑(j i).rep) countM ?_
  let T := fun z : Σ i, Fin (m i) => (j z.1).rep ((a z.1).gens.get z.2)
  refine Operators.Full.pack (Γ := Γ.bindFin m) (p := fun z : Σ i, Fin (m i) => (j z.1).p) (V := fun z => (j z.1).V)
    (fun z => c z.1) T (h₁.liftFin m) ?_
  refine Elimination.map_rows (Γ := Γ.bindFin m) (p := fun z : Σ i, Fin (m i) => (j z.1).p) (V := fun z => (j z.1).V)
    (l := fun z => (c z.1).gens)
    (cs := fun z => (c z.1).tests) (fun z => ⇑(T z)) (countN.liftFin m) ?_
  exact atBasis h

end Pure

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

module

public import Isomorphism.LogSquared.LightRAM.RowProducts

@[expose] public section

/-! # Saturate over the original field with a prime-field bound on every intermediate list -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open GI.RAM.Formula GI.RAM.First.Image GI.RAM.Quartic
open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay
variable {α : Type} {Γ : Formula.Context α}

open Elimination

namespace AlgebraRound

variable {p n k : α → ℕ} [∀ i, Fact (p i).Prime]
    {K V : α → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
    [∀ i, Algebra (ZMod (p i)) (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (ZMod (p i)) (V i)] [∀ i, Module (K i) (V i)]
    [∀ i, IsScalarTower (ZMod (p i)) (K i) (V i)]
    {c : ∀ i, Basis (Fin (k i)) (ZMod (p i)) (K i)}
    (a : ∀ i, Basis (Fin (n i)) (K i) (V i))

private theorem space {p : ℕ} [Fact p.Prime] {K V : Type} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module (ZMod p) V] [Module K V] {n : ℕ}
    (a : Basis (Fin n) K V) (ds : List (V →ₗ[ZMod p] ZMod p))
    (op : List (End K V)) (x : V) (r : ℕ) :
    (Elimination.rows ds (saturate (Coordinates.fromBasis a).tests op [x] r)).length ≤
      Elimination.capacity p (n + 1) ds.length := by
  have h : (saturate (Coordinates.fromBasis a).tests op [x] r).length ≤ n+1 := by
    cases r with
    | zero => exact Nat.succ_le_succ (Nat.zero_le _)
    | succ j =>
      have s := saturate_length (Coordinates.fromBasis a).tests op [x] j
      simp only [Coordinates.fromBasis,List.length_map,List.length_finRange] at s
      exact Nat.le_succ_of_le s
  exact (Elimination.rows_length _ _).trans (Nat.add_le_add (Nat.add_le_add_right h _) (Nat.mul_le_mul_right _ h))

set_option maxHeartbeats 350000 in
theorem close (h : Nonunit.Visible Γ c) (hn : Num Γ n)
    (ops : ∀ i, List (End (K i) (V i)))
    (act : BlockRun.Operators (fun i => (Coordinates.fromBasis (tower (c i) (a i))).tests)
      ops (fun _ g v => g v) Γ)
    (x : ∀ i, V i)
    (hx : Word Γ (fun i => Elimination.row (Coordinates.fromBasis (tower (c i) (a i))).tests (x i))) :
    Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (c i) (a i))).tests
      (saturate (Coordinates.fromBasis (a i)).tests (ops i) [x i] (n i))) := by
  let ds := fun i => (Coordinates.fromBasis (tower (c i) (a i))).tests
  have hd := Nonunit.basis_width (fun i => tower (c i) (a i)) (hn.mul h.size)
  let l := fun i => saturate (Coordinates.fromBasis (a i)).tests (ops i) [x i]
  let v := fun i j => Elimination.rows (ds i) (l i j)
  let Δ := (Γ.bindFin n).adjoin (fun z => v z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have start : Word Γ (fun i => v i 0) := Elimination.singleton hx
  have next : Word Δ (fun z => v z.1 (z.2.val+1)) := by
    let ys := fun z : Σ i, Fin (n i) => l z.1 z.2.val
    have he := (act.pull inc).extend (hd.weaken inc) ys (Word.input Δ none)
    have out := BlockRun.orderedBasis (Γ := Δ) (p := fun z => p z.1) (V := fun z => V z.1)
      (K := fun z => K z.1) (b := fun z => c z.1) (n := fun z => n z.1)
      (fun z => a z.1) (h.weaken inc) (hn.weaken inc)
      (fun z => extendRows (ops z.1) (ys z)) he
    apply out.congr
    intro z
    dsimp only [v,ys,l]
    rw [saturate]
    rfl
  exact Word.iterateFin (v := v) start hn next
    (Elimination.capacity_num h.prime (hn.add (Num.const _ 1)) hd)
    (fun i j _ => space (a i) (ds i) (ops i) (x i) j)

end AlgebraRound

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

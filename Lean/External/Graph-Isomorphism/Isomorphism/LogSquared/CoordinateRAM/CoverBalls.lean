module

public import Isomorphism.LogSquared.CoordinateRAM.RegularCover

@[expose] public section

/-! # Enumerate commutator balls at any requested depth under the group order cap -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic

variable {α : Type} {Γ : Formula.Context α}

namespace CoverPlay

open GI.LogSquared.Coordinates.Native.Peel
open GI.RAM.First.Affine.Chart GI.RAM.First.Quartic.Inflation.Affine
open scoped commutatorElement

variable {G : α → Type} [∀ i, Group (G i)] [∀ i, DecidableEq (G i)]
    {m : α → ℕ} {u : ∀ i, G i →* Perm (m i)} {s : ∀ i, List (G i)}
    (inj : ∀ i, Function.Injective (u i))
variable [∀ i, Finite (G i)]
    (hm : Num Γ m) (hc : Num Γ (fun i => Nat.card (G i)))
    (hs : PermList Γ (fun i => (s i).map (u i)))
    {k : α → ℕ} (hk : Num Γ k)

include inj hm hc hs hk

theorem balls : PermList Γ (fun i => (ball (s i) (k i)).map (u i)) := by
  let t := fun i => NormalList.commutators (s i) (s i)
  have ht : PermList Γ (fun i => (t i).map (u i)) := by
    apply Word.congr (hs.commutators hs hm)
    intro i
    simp only [NormalList.commutators,t,List.map_flatMap,List.flatMap_map,
      List.map_map,Function.comp_def,map_commutatorElement]
  apply Word.congr (Seed.limited_word (fun i => Service.right (G i)) (fun _ => 1)
    u t hm hc hk ht (regular inj))
  intro i
  let e := Seed.limited_eq (Service.right (G i)) 1 (t i) (Nat.card (G i)) (k i)
    (GI.LogSquared.Coordinates.Native.Peel.bound (s i) (k i))
  exact congrArg (fun l => (Codec.permutation (m i)).list.put (l.map (u i))) e

theorem predecessor {g x y : ∀ i, G i}
    (hg : Scan.Table Γ (fun i => u i (g i))) (hx : Scan.Table Γ (fun i => u i (x i)))
    (hy : Scan.Table Γ (fun i => u i (y i))) :
    Num Γ (fun i => bit (test (s i) (k i) (g i) (x i,y i) = true)) := by
  have p : Scan.Table Γ (fun i => u i (g i * ⁅x i,y i⁆)) := by
    simp only [map_mul,map_inv,commutatorElement_def]
    exact hg.mul (((hx.mul hy hm).mul (hx.inv hm) hm).mul (hy.inv hm) hm) hm
  refine (occurs inj (s := fun i => ball (s i) (k i)) hm (balls inj hm hc hs hk)
    (x := fun i => g i * ⁅x i,y i⁆) p).congr ?_
  intro i
  exact congrArg bit (propext decide_eq_true_iff.symm)

end CoverPlay

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

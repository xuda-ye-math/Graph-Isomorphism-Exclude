module

public import Isomorphism.LogSquared.MatchRAM.Zip

@[expose] public section

/-! # Enumerating each trial graph as an ordered product subgroup -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.MatchPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.Quartic
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Wide.Wire.ModelPlay
variable {a b : α → Deck} {x y : ∀ i, (a i).G} {l : ∀ i, List (a i).G}

open GI.Faithful.Enumeration

theorem trial (w : Ready Γ a) (v : Ready Γ b)
    {t : ∀ i, List (b i).G} (h : Items Γ a l) (k : Items Γ b t) :
    Items Γ (fun i => pair (a i) (b i)) (fun i =>
      words ((l i).zip (t i)) ((a i).rows.length * (b i).rows.length)) := by
  apply QuarticProjection.enumerate (G := fun i => (a i).G × (b i).G)
    (fun i => join (a i) (b i)) (fun i => joint_injective _ _)
    (w.size.add v.size) (w.rows.count.mul v.rows.count) _ _ (zipped w v h k)
  intro i
  rw [Nat.card_prod]
  exact Nat.mul_le_mul (a i).card (b i).card

set_option maxHeartbeats 700000 in
theorem graphs (w : Ready Γ a) (v : Ready Γ b) :
    Blocks Γ (fun i => pair (a i) (b i))
      (fun i => Models.trials (a i).rows (b i).rows) := by
  let u := fun i => Models.candidates (a i).rows
  let t := fun i => Models.candidates (b i).rows
  let f := fun i (x : List (a i).G) (y : List (b i).G) => words (List.zip x y)
    ((a i).rows.length * (b i).rows.length)
  let n := fun i => (u i).length
  let m := fun z : Σ i, Fin (n i) => (t z.1).length
  have x := candidates w
  have y := candidates (v.lift n)
  refine Archive.flatMap (f := fun i => (pair (a i) (b i)).block) u
    (fun i r => (t i).map (f i r)) x.count ?_
  refine Archive.map (Γ := Γ.bindFin n) (f := fun z => (pair (a z.1) (b z.1)).block)
    (fun z => t z.1) (fun z => f z.1 ((u z.1).get z.2)) y.count ?_
  exact trial ((w.lift n).lift m) ((v.lift n).lift m) (x.entries.lift m) y.entries

end GI.LogSquared.Wide.Wire.MatchPlay
end

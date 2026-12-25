module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixMerge

@[expose] public section

/-! # Read the prefix arrow from the reached letter extensions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed.Local

namespace PrefixRead

variable {G K I : α → Type} [∀ i, Group (G i)] [∀ i, Group (K i)]
    {n : α → ℕ} {U : ∀ i, (G i × K i) →* Perm (n i)}
    {F : ∀ i, ∀ p : Pair (G i × K i), p.Reply}
    {A : ∀ i, Named (G i) (I i)}
    (D : ∀ i, Prefix.Data (A i) (K i)) (k : α → ℕ)
    (c : ∀ i, Prefix.Cache (A i) (K i))
    (x : ∀ i, (A i).Frame) (w : ∀ i, G i) (j : ∀ i, I i)

def extensions (i : α) :=
  if 0 < k i then (D i).letters (j i) else []

theorem arrow (h : Service Γ U F)
    (start : Word Γ (fun i => Solvable.reply (U i)
      (Prefix.atom (A i) (D i) (x i) (some (j i)) (w i))))
    (count : Num Γ (fun i => (extensions D k j i).length))
    (entries : Word (Γ.bindFin fun i => (extensions D k j i).length)
      (fun z => Solvable.reply (U z.1) (Prefix.readAt (A z.1) (D z.1) (c z.1)
        (Prefix.push (A z.1) (x z.1) (j z.1) ((extensions D k j z.1).get z.2)) (w z.1)))) :
    Word Γ (fun i => Solvable.reply (U i)
      ((Prefix.arrow (A i) (D i) (k i) (c i) (x i) (j i) (w i)).run (F i))) := by
  apply (h.chainMap (fun i => Prefix.atom (A i) (D i) (x i) (some (j i)) (w i))
    (extensions D k j)
    (fun i v => Prefix.readAt (A i) (D i) (c i) (Prefix.push (A i) (x i) (j i) v) (w i))
    start count entries).congr
  intro i
  unfold Prefix.arrow extensions
  split <;> rfl

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

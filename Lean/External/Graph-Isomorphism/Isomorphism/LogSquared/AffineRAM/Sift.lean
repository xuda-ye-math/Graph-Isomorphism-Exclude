module

public import Isomorphism.LogSquared.AffineRAM.Request

@[expose] public section

/-! # Lift the short comparison through the original paired sifting chain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM.ModuleStep
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.LogSquared.Feedback GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem Positive Leaf)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
variable {α : Type} {Γ : Formula.Context α} {j : ℕ}
    {K : GI.LogSquared.Cyclic.Block}

open GI.Vector.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.RAM.First.Quartic.Inflation
open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect
open GI.RAM.Quartic
open GI.LogSquared.Affine (Rows)
open GI.LogSquaredBudget (domain domain_le product sum power)
set_option maxRecDepth 5000
set_option maxHeartbeats 900000

open GI.RAM.First.Quartic.Inflation.Affine.ShortDomain
open GI.RAM.ShortRead.Pullback (coset)
open GI.Quartic.Large.Linear.Jobs.ChartRAM
namespace Intersection
variable (K : GI.LogSquared.Cyclic.Block)
variable {m n : ℕ}


variable {G : α → Type} [∀ i, Group (G i)] {m n : α → ℕ}
    (g : ∀ i, List (G i)) (u : ∀ i, G i →* Perm (m i)) (f : ∀ i, G i →* Perm (n i))

theorem all_word (hm : Num Γ m) (p : PermList Γ (fun i => (g i).map (u i))) :
    Word Γ (fun i => coset (u i) ⟨g i,1⟩) := by
  apply Word.congr (Word.append p (Scan.Table.identity hm))
  intro i
  change _ = (Codec.permutation (m i)).list.put ((g i).map (u i)) ++
    (Codec.permutation (m i)).put (u i 1)
  rw [map_one]

def image {B : Type} [Group B] {k : ℕ} (l : List B) (t : B →* Perm k) :=
  (GeneratorCoset.mk l 1).project t

theorem paired (hu : ∀ i, Function.Injective (u i))
    (hm : Num Γ m) (hn : Num Γ n) (h : ∀ i, 2 ≤ n i)
    (p : PermList Γ (fun i => (g i).map (u i)))
    (q : PermList Γ (fun i => (g i).map (f i)))
    (r : ∀ i, Option (GeneratorCoset (Perm (n i))))
    (a : Word Γ (fun i => Meet.tag (r i))) :
    Plays Γ (fun i => log K (image (g i) (f i)) (h i) (r i))
      (fun i => reply (u i)
        ((Lifts.compute (u i) (MonoidHom.id _) (hu i) Function.injective_id (f i) (g i)).pullAnswer 1
          ((r i).bind fun t => result K (image (g i) (f i)) t (h i)))) := by
  have y := all_word g f hn q
  have z := all_word g u hm p
  apply (Intersection.apply K (fun i => image (g i) (f i)) r h hn y a).finish
  intro β e hw
  exact Replies.pullAnswer (fun i => u (e i)) (fun i => MonoidHom.id (Perm (n (e i))))
    (fun i => hu (e i)) (fun _ => Function.injective_id) (hm.reindex e) (hn.reindex e)
    (fun i => f (e i)) (fun i => ⟨g (e i),1⟩)
    (fun i => (r (e i)).bind fun t => result K (image (g (e i)) (f (e i))) t (h (e i)))
    (z.reindex e) (y.reindex e) (hw.congr fun i => WindowCall.plain_reply _)

end Intersection

end GI.LogSquared.ProjectionRAM.ModuleStep
end

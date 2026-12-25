module

public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import GIMachine.First.Affine.Chart.Letters.Section
public import GIMachine.First.Direct.Coordinate.Decode
public import GIMachine.First.Direct.Mask.Lifts
public import GIMachine.First.Direct.Mask.Tests
public import GIMachine.First.Direct.Mask.Columns

@[expose] public section

/-!
# Active letters in a large simple section

A lifted three-cycle is visible on both domains. Its projected
action supplies the triple test. Its faithful action determines
whether insertion into a specified coordinate fixes the origin.
These tests suffice for both majority computations.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Direct GI.RAM.First.Direct.Coordinate
open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Joint

namespace Recognition

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {a : ℕ}
    (u : ∀ i, Section (d i) (s i) (H i)) (w : ∀ i, (u i).Seed)
    (hd : ∀ i, 5 ≤ d i) (bound : ∀ i, Simple.ExceptionalOrder.{0} (d i) a)
    (hl : ∀ i, ¬ (w i).order ≤ (Scales.mk (d i)).P ^ Simple.sparseExponent a 0)

theorem prepare (g : Given Γ u) (t : Seeded Γ u w) (dd : Num Γ d) :
    Affine.Chart.Letters.Ready Γ (fun i => frame (w i) (hd i) (bound i) (hl i)) :=
  Affine.Chart.Letters.sectionReady Affine.Chart.Locate.candidatesComputer
    u w hd bound (fun i => Nat.lt_of_not_ge (hl i)) g.size dd (g.read _ g.lower) t.root

theorem triple (g : Given Γ u) (t : Seeded Γ u w)
    (ready : Affine.Chart.Letters.Ready Γ (fun i => frame (w i) (hd i) (bound i) (hl i)))
    (k : ∀ i, (w i).Index)
    (x y z : ∀ i, Fin (natural (w i) (hd i) (bound i) (hl i)).v)
    (hk : Num Γ (fun i => (k i).val)) (hx : Num Γ (fun i => (x i).val))
    (hy : Num Γ (fun i => (y i).val)) (hz : Num Γ (fun i => (z i).val)) :
    Num Γ (fun i => Image.bit (Simple.Support.triple
      (Label.Marks.piece ((u i).M (natural (w i) (hd i) (bound i) (hl i)).coordinates) (k i))
      (x i) (y i) (z i))) := by
  let F := fun i => frame (w i) (hd i) (bound i) (hl i)
  let n := fun i => (F i).cycles.length
  have ht := (ready.liftFin n).natural (g := fun z => (F z.1).cycles.get z.2) ready.cycle
  exact Mask.triple_num u w g t (fun i => (natural (w i) (hd i) (bound i) (hl i)).large)
    (fun i => (F i).z.recognize) (fun i => (F i).cycles)
    (fun i => Mask.cover (w i) (hd i) (bound i) (hl i)) ready.count ready.length
    (Mask.lifts w hd bound hl ready) ht k x y z hk hx hy hz

theorem mask (g : Given Γ u) (t : Seeded Γ u w)
    (ready : Affine.Chart.Letters.Ready Γ (fun i => frame (w i) (hd i) (bound i) (hl i))) :
    Word Γ (fun i => List.ofFn fun y => decide
      (y ∈ Label.Marks.marked ((u i).M (natural (w i) (hd i) (bound i) (hl i)).coordinates))) := by
  apply Mask.marked (fun i => (u i).M (natural (w i) (hd i) (bound i) (hl i)).coordinates)
    t.count ready.count
  intro β Δ e inc
  exact triple (fun j => u (e j)) (fun j => w (e j)) (fun j => hd (e j))
    (fun j => bound (e j)) (fun j => hl (e j))
    (g.pull e inc.port inc.value) (t.pull e inc.port inc.value)
    (ready.pull e inc.port inc.value)

end Recognition
end GI.Quartic.TableRAM.Primitive


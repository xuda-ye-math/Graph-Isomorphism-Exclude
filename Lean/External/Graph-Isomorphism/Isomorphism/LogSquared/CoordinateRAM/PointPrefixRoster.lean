module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixRosterBound

@[expose] public section

/-! # Read every frame up to the prescribed depth by a bounded loop -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead GI.LogSquared.Positions GI.LogSquared.Positions.Mixed
open GI.Position.Batches GI.Position.Batches.Coupling
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

namespace PrefixRead

open GI.LogSquared.Models
namespace Roster
variable {X Y : α → Type} {v : ∀ i, CoverTable (X i)} {f : ∀ i, CoverTable (Y i)}
    {x : ∀ i, List (X i) × List (Y i)}

theorem budget {n s t b : α → ℕ} (hn : Num Γ n) (hs : Num Γ s)
    (ht : Num Γ t) (hb : Num Γ b) :
    Num Γ (fun i => rosterBudget (n i) (s i) (t i) (b i)) := by
  have one := Num.const Γ 1
  have m := ((hn.add one).add (hn.mul hs)).add ((hn.add one).add (hn.mul ht))
  exact (hb.add one).add (hb.mul ((m.add one).add m))

theorem scan {n b : α → ℕ} (nv : Num Γ (fun i => (v i).rows.length))
    (nf : Num Γ (fun i => (f i).rows.length)) (hn : Num Γ n) (hb : Num Γ b)
    (size : ∀ i d, d ≤ n i → (Pairs.scan (v i).rows (f i).rows d).length ≤ b i) :
    Seen Γ v f (fun i => Pairs.scan (v i).rows (f i).rows (n i)) := by
  let l := fun i d => Pairs.scan (v i).rows (f i).rows d
  let w := fun i d => book (l i d) (stamp (v i) (f i))
  let Δ := (Γ.bindFin n).adjoin (fun z => w z.1 z.2.val)
  have inc : Inclusion Γ Δ Sigma.fst := ⟨some ∘ some,fun _ _ => rfl⟩
  have old : Seen Δ (fun z => v z.1) (fun z => f z.1)
      (fun z => l z.1 z.2.val) := Word.input Δ none
  refine Word.iterateFin (v := w) (empty v f) hn ?_ (budget hn nv nf hb)
    (fun i d hd => roster_length (v i) (f i) (n i) (b i) d hd (size i d hd))
  exact next old (nv.weaken inc) (nf.weaken inc)

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

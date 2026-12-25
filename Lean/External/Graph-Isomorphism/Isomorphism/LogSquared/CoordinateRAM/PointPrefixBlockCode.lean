module

public import Isomorphism.LogSquared.CoordinateRAM.PointPrefixBlockRank

@[expose] public section

/-! # Read a global frame code from a site and a local letter index -/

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

variable {I : Type} {V : I → Type}

theorem block_code (l : CoverTable I) (t : ∀ i, CoverTable (V i)) (g : CoverTable (Σ i, V i))
    (e : g.rows = l.rows.flatMap (fun i => (t i).rows.map (Sigma.mk i)))
    (i : I) (s : Fin (t i).rows.length) :
    rank g ⟨i,(t i).rows.get s⟩ =
      offset l.rows (fun a => (t a).rows.length) (rank l i) + s.val := by
  generalize hn : rank l i = n
  let k := position l i
  have hk : k.val = n := hn
  have h : ∀ j : Fin (t (l.rows.get k)).rows.length,
      rank g ⟨l.rows.get k,(t (l.rows.get k)).rows.get j⟩ =
        offset l.rows (fun a => (t a).rows.length) n + j.val := by
    intro j
    rw [block_get l t g e, hk]
  rw [show l.rows.get k = i from retrieve l i] at h
  exact h s

end Roster

end PrefixRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end

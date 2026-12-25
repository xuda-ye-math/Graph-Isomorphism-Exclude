module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Abelian.Transfer
public import GIMachine.First.Affine.Single.Marks.Action
public import GIMachine.First.Affine.Single.Marks.Query
public import GIMachine.First.Affine.Single.Letters.Compute

@[expose] public section

/-!
# Synchronising a large radical column

The upper generators have two images. One is on the natural letters
and one is on the current rows. The latter is transferred from the
ambient generators because the image presentation is faithful.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

namespace Natural

variable {a : ℕ} {aut : Family a}

structure Column (aut : Family a) where
  z : Affine.Chart.Job
  hs : ¬ z.Small a
  n : ℕ
  τ : RightAction z.x.P (Fin n)
  hb : z.B.group ≤ τ.toPerm.ker
  p : Fin n

namespace Column

variable (c : Column aut)

abbrev r := c.z.w.reps.length
abbrev v := c.z.size aut c.hs
abbrev move := Affine.Single.Marks.action c.z aut c.hs
abbrev marking := Affine.Single.Letters.natural c.z aut c.hs c.τ c.hb c.p
abbrev stabilizer := Radical.row (B := c.z.B) (U := c.z.U) c.τ c.hb c.p
  (Affine.Single.Letters.coordinates c.z aut c.hs)

end Column

variable {α β : Type} {Γ : Context α} {c : α → Column aut}

structure Data (Γ : Context α) (c : α → Column aut) : Prop where
  n : Num Γ (fun i => (c i).n)
  p : Num Γ (fun i => (c i).p.val)
  r : Num Γ (fun i => (c i).r)
  v : Num Γ (fun i => (c i).v)
  letters : PermList Γ (fun i => (c i).z.U.gens.map (c i).move)
  rows : PermList Γ (fun i => (c i).z.U.gens.map (c i).τ.toPerm)

theorem Data.weaken (k : Data Γ c) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Data Δ (c ∘ e) :=
  ⟨k.n.pull e inc.port inc.value,k.p.pull e inc.port inc.value,k.r.pull e inc.port inc.value,
    k.v.pull e inc.port inc.value,Word.pull k.letters e inc.port inc.value,
    Word.pull k.rows e inc.port inc.value⟩

theorem data (h : Affine.Chart.Seeded Γ (fun i => (c i).z))
    (hn : Num Γ (fun i => (c i).n)) (hp : Num Γ (fun i => (c i).p.val))
    (ht : PermList Γ (fun i => (c i).z.x.gens.map (c i).τ.toPerm)) :
    Data Γ c := by
  let z := fun i => (c i).z
  have machine := Affine.Chart.Letters.computerWith Affine.Chart.Locate.candidatesComputer aut
  have known := Affine.Chart.large_known z (fun i => (z i).U) Affine.Chart.orbit h
    h.upper machine (fun i => (c i).hs)
  refine ⟨hn,hp,Affine.Chart.count Affine.Chart.orbit z h,
    machine.size z h (fun i => (c i).hs),known.2,?_⟩
  exact Atom.Lift.transfer (fun i => (z i).x.P.subtype) (fun i => (c i).τ.toPerm)
    (fun i => (z i).x.P.subtype_injective) (fun i => (z i).x.gens) (fun i => (z i).U.gens)
    (fun i => (z i).x.generated) h.data.size hn h.data.ambient ht h.upper

end Natural

end GI.Quartic.TableRAM.Primitive.Abelian


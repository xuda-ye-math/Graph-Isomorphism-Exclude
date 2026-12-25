module

public import Isomorphism.LogSquared.FrameRAM.LocalDetectHull

@[expose] public section

/-! # Moving rank queries and subgroup tests through a table inclusion -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g h : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open DualAxis.Detect

namespace Member
variable (w : Member Γ S) (d : Read Γ a)
include w d

theorem enter (x : ∀ i, S i) (hx : Label Γ (a := a) (fun i => (x i).val)) :
    Label Γ (a := fun i => (a i).cut (S i)) x := by
  let b := fun i => (a i).cut (S i)
  let n := fun i => (b i).order
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have he := (w.pull inc).forget (d.lift n)
    (fun z => (b z.1).labels.rows.get z.2) (numbered _)
  apply row (L := fun i => (b i).labels) (b := x) (w.rows d).count
  apply (bit_eq_num (hx.liftFin n) he).congr
  intro z
  let r : S z.1 → ℕ := Roster.rank (a z.1).labels ∘ (S z.1).subtype
  have hi : Function.Injective r := (Roster.rank_inj (a z.1).labels).comp (S z.1).subtype_injective
  let t : S z.1 := (b z.1).labels.rows.get z.2
  exact congrArg bit (propext (show r (x z.1) = r t ↔ x z.1 = t from hi.eq_iff))

theorem inside {T : ∀ i, Subgroup (S i)}
    (u : Member Γ (a := fun i => (a i).cut (S i)) T) :
    Member Γ (a := a) (fun i => (T i).map (S i).subtype) := by
  constructor
  intro β Δ e inc x hx
  let b := fun i => (a (e i)).cut (S (e i))
  let n := fun i => (b i).order
  let t := fun z : Σ i, Fin (n i) => (b z.1).labels.rows.get z.2
  let j : Inclusion Δ (Δ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have k := Loaded.extend inc j
  have ht := numbered (Γ := Δ) (fun i => (b i).labels)
  have hy := (w.pull k).forget (d.pull k) t ht
  exact anyRow (fun i => (b i).labels) ((w.rows d).count.weaken inc)
    (fun i y => y ∈ T (e i) ∧ (S (e i)).subtype y = x i)
    (bit_and (u.test k t ht) (Read.equalLabel hy (h := fun z : Σ i, Fin (n i) => x z.1) (hx.liftFin n)))

end Member
end Local

end Node

end GI.LogSquared.FrameRAM
end

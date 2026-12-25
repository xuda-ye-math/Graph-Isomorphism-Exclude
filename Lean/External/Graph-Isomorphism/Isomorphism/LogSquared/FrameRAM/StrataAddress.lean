module

public import Isomorphism.LogSquared.FrameRAM.StrataDirectory

@[expose] public section

/-! # Recovering all passive labels from a permutation in the displayed host -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM.ListedPair.Strata

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.FiniteAlgebra.Transport GI.Position GI.Position.Batches
open scoped _root_.Classical

open GI.LogSquared.Models GI.RAM.First.Affine.Chart
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.RAM.First.Quartic.LabelScheme GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open Node
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.RAM.QuarticProjection GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.Quartic
open Node.Local Node.Local.Tape GI.RAM.Auxiliary.SingleExponential.Double
variable {α : Type} {Γ : Formula.Context α}
    {J : α → Type} {U : ∀ i, J i → Type} [∀ i j, Group (U i j)]
    {d : ∀ i, RegularOrder (U i) Unit}

def addresses {K : Type} {B : K → Type} [∀ j, Group (B j)] (a : RegularOrder B Unit)
    (g : Full B Unit) : List ℕ :=
  a.sites.rows.map (fun j => Roster.rank (a.labels j) (g.1 j))

theorem Directory.pull (h : Directory Γ d)
    {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Directory Δ (fun i => d (e i)) := readKeys ((writeKeys h).weaken inc)

theorem Directory.addresses (h : Directory Γ d) (g : ∀ i, Full (U i) Unit)
    (hg : Scan.Table Γ (fun i => (d i).action (g i))) :
    Word Γ (fun i => Codec.nat.list.put (Strata.addresses (d i) (g i))) := by
  let n := fun i => (d i).sites.rows.length
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  have index := Num.finIndex Γ n
  have r := (h.read.pull inc).atIdentity (fun z => g z.1) (hg.liftFin n)
    (fun z => (d z.1).sites.rows.get z.2) (index.congr fun _ => (Roster.rank_at _ _).symm)
    (h.one inc Sigma.snd index)
  apply (h.read.count.put.append (Restrict.map_fields_word (l := fun i => (d i).sites.rows)
    (f := fun i j => Roster.rank ((d i).labels j) ((g i).1 j)) h.read.count r)).congr
  intro i
  change Codec.nat.put _ ++ _ = Codec.nat.put (Strata.addresses (d i) (g i)).length ++ fields _
  rw [Strata.addresses,List.length_map]

theorem extract {I : α → Type} {T : ∀ i, I i → Type} [∀ i j, Group (T i j)]
    {a : ∀ i, RegularOrder (T i) (Fin (d i).degree)}
    (hd : Directory Γ d) (ha : RegularOrder.Read Γ a)
    (order : ∀ i y, Roster.rank (a i).tail y = y.val)
    (x : ∀ i, Full (T i) (Fin (d i).degree)) (y : ∀ i, Full (U i) Unit)
    (sync : ∀ i, (x i).2 = (d i).action (y i))
    (hx : Scan.Table Γ (fun i => (a i).action (x i))) :
    Word Γ (fun i => Codec.nat.list.put (addresses (d i) (y i))) := by
  let n := fun i => (d i).degree
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply hd.addresses
  apply Scan.table hd.read.degree
  apply ((ha.pull inc).passive (fun z => x z.1) (hx.liftFin n)
    Sigma.snd ((Num.finIndex Γ n).congr fun z => (order z.1 z.2).symm)).congr
  intro z
  rw [order,sync]

end GI.LogSquared.FrameRAM.ListedPair.Strata
end

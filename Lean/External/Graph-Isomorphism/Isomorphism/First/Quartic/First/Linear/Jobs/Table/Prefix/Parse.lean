module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Entry
public import GIMachine.First.Quartic.Radical.Shared

@[expose] public section

/-!
# Reading the joint packet

Each vector of parents starts with its length. Exactly one bit per
point follows the vector. Removing these bits exposes the paired
extension generators, whose second columns form the auxiliary group.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Faithful GI.Tables GI.Tables.Fixed
open GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Tables.Fixed.Joint GI.RAM.First.Direct.Coordinate
open GI.Graph.FirstPlans.Frame.Layers.Primitive.Nonabelian (modeCode)

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {l : ∀ i, (u i).Labels}

structure Parsed (Γ : Context α) (u : ∀ i, Section (d i) (s i) (H i))
    (l : ∀ i, (u i).Labels) : Prop where
  size : Num Γ s
  points : Num Γ (fun i => (l i).n)
  clusters : Num Γ (fun i => (l i).m)
  mode : Num Γ (fun i => modeCode (l i).labels.mode)
  parent : Word Γ (fun i => (Codec.nat.vector (l i).n).put (fun j => ((l i).layer.parent j).val))
  mask : Word Γ (fun i => List.ofFn fun j => decide (j ∈ (l i).active))
  cols : Scan.Batch Γ (fun i => pairs (u i) (l i))

theorem parse (h : Word Γ (fun i => wire (u i) (l i) (modeCode (l i).labels.mode))) :
    Parsed Γ u l := by
  simp only [First.Direct.Coordinate.wire,List.append_assoc] at h
  obtain ⟨hs,h⟩ := Labels.readNat h
  obtain ⟨hp,h⟩ := Labels.readNat h
  obtain ⟨hm,h⟩ := Labels.readNat h
  obtain ⟨ha,h⟩ := Labels.readNat h
  let keys := fun i => (Tables.Packet.columnCodec (s i) (l i).n).list.put (pairs (u i) (l i))
  let mask := fun i => List.ofFn fun j => decide (j ∈ (l i).active)
  have tail : Word Γ (fun i => mask i ++ keys i) :=
    (h.afterFields (hp.add (Num.const _ 1))).congr (fun _ => Quartic.Transitive.after_vector _ _)
  have cols : Word Γ keys := by
    apply (tail.drop hp).congr
    intro i
    have eq : (mask i).length = (l i).n := List.length_ofFn
    exact eq ▸ List.drop_left (l₁ := mask i) (l₂ := keys i)
  exact ⟨hs,hp,hm,ha,
    (Restrict.before_word h tail).congr (fun _ => Restrict.before_append _ _),
    (Restrict.before_word tail cols).congr (fun _ => Restrict.before_append _ _),cols⟩

theorem Parsed.auxiliary (data : Parsed Γ u l) :
    PermList Γ (fun i => (l i).extra.gens.map (l i).extra.group.subtype) := by
  apply Word.congr (First.Direct.Extension.right data.size data.points data.cols)
  intro i
  apply congrArg (Codec.permutation _).list.put
  simp only [pairs,Labelling.extra,Joint.Extension.labels,List.map_map]
  rfl

variable {r : Rates} {a : ℕ} {z : α → Scene r a}

theorem Visible.parsed (v : Visible Γ z) (h : ∀ i, ¬ IsMulCommutative (z i).factor.U) :
    Parsed Γ (fun i => (z i).joint (h i)) (fun i => (z i).chosen (h i)) :=
  parse (v.report h)

end GI.Quartic.TableRAM.Primitive


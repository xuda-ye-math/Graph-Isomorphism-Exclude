module

public import GIMachine.First.Direct.Coordinate.Double
public import GIMachine.First.Direct.Mask.Duplicate

@[expose] public section

/-!
# Rendering a column and its duplicate as a labelled joint packet

Both copies share a parent layout and a mask. The column generator
list uses the first projection as the visible ambient permutation.
The mode field comes from the successful branch of the order test.
-/

namespace GI.RAM.First.Direct.Coordinate

open Formula GI.Tables GI.Tables.Fixed.Joint

section Packet

variable {H : Type} [Group H] {d s : ℕ} (x : Section d s H) (z : x.Labels)

def pairs := x.extension.gens.map fun g => (x.base.action g.val.1.val,z.points.toPerm g)

def wire (mode : ℕ) :=
  (Codec.nat.put s ++ (Codec.nat.put z.n ++ (Codec.nat.put z.m ++
    (Codec.nat.put mode ++ ((Codec.nat.vector z.n).put (fun i => (z.layer.parent i).val) ++
      List.ofFn (fun i => decide (i ∈ z.active))))))) ++
    (Tables.Packet.columnCodec s z.n).list.put (pairs x z)

end Packet

variable {α : Type} {Γ : Context α} {d s n b : α → ℕ} {H : α → Type}
    [∀ i, Group (H i)] {u : ∀ i, Section (d i) (s i) (H i)}
    {w : ∀ i, (u i).Seed} {f : ∀ i, Rule (w i) (b i)}

def Action (Γ : Context α) (u : ∀ i, Section (d i) (s i) (H i))
    (ρ : ∀ i, RightAction (u i).acting (Fin (n i))) : Prop :=
  ∀ (k : α → ℕ) (g : ∀ t : Σ i, Fin (k i), (u t.1).acting),
    Scan.Table (Γ.bindFin k) (fun t => (u t.1).base.action (g t).val) →
    Scan.Table (Γ.bindFin k) (fun t => (ρ t.1).toPerm (g t))

theorem action (h : Given Γ u) (hs : Seeded Γ u w) (hb : Num Γ b) (hf : Readable Γ f)
    (ρ : ∀ i, RightAction (u i).acting (Fin ((w i).reps.length * b i)))
    (he : ∀ i, Realizes (w i) (f i) (ρ i)) : Action Γ u ρ :=
  fun k g hg => table (h.liftFin k) (hs.liftFin k) (hb.liftFin k) (hf.liftFin k)
    (fun t => ρ t.1) (fun t => he t.1) g hg

theorem render (h : Given Γ u) (z : ∀ i, Column (u i)) (mode : ℕ)
    (hn : Num Γ (fun i => (z i).n)) (hm : Num Γ (fun i => (z i).m)) (hb : Num Γ b)
    (hp : ∀ i (y : Fin (z i).n), ((z i).layer.parent y).val = y.val / b i)
    (ha : Word Γ (fun i => List.ofFn fun y => decide (y ∈ (z i).active)))
    (hc : Scan.Batch Γ (fun i => pairs (u i) (z i).labels)) :
    Word Γ (fun i => wire (u i) (z i).labels mode) := by
  have header := h.size.put.append (((Num.const Γ 2).mul hn).put.append
    (((Num.const Γ 2).mul hm).put.append ((Num.const Γ mode).put.append
      ((both_parents z hn hm hb hp).append (duplicate (A := fun i => (z i).active) ha)))))
  exact header.append hc

end GI.RAM.First.Direct.Coordinate

module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Kernel
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Number

@[expose] public section

/-!
# Auxiliary permutation bases in their requested orders

An auxiliary base can be shorter than the label set, or can repeat
labels. Each entry is numbered by a separate representative lookup.
The pointwise computation uses this list in the supplied order.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM

open Formula Image GI.Faithful GI.Position GI.Position.Batches GI.Position.Equalizer
open GI.RAM.ShortRead GI.RAM.First.Affine.Chart
open EqualizerRAM

theorem Numbered.points {α : Type} {Γ : Formula.Context α} {L : α → Labels} (h : Numbered Γ L)
    (l : ∀ i, List (L i).H)
    (hl : PermList Γ (fun i => (l i).map (L i).u)) :
    Word Γ (fun i => Codec.nat.list.put
      ((l i).map fun g => ((L i).number ((L i).point g)).val)) := by
  let k := fun i => (l i).length
  have hk := Atom.Probe.count (l := l) (f := fun i => (L i).u) hl
  have hq := Atom.Probe.entries (l := l) (f := fun i => (L i).u) hl h.degree
  have hv := (h.liftFin k).number (fun z => (l z.1).get z.2) hq
  apply (Word.vector hk (f := fun i j => ((L i).number ((L i).point ((l i).get j))).val) hv).congr
  intro i
  exact congrArg Codec.nat.list.put (List.ofFn_getElem_eq_map (l i)
    (fun g => ((L i).number ((L i).point g)).val))

variable {α : Type} {Γ : Formula.Context α} {H P Y : α → Type}
    [∀ i, Group (H i)] [∀ i, DecidableEq (H i)]
    [∀ i, Fintype (P i)] [∀ i, DecidableEq (P i)]
    [∀ i, Fintype (Y i)] [∀ i, DecidableEq (Y i)]
    {n b m : α → ℕ} (u : ∀ i, H i →* Perm (n i))
    (ρ : ∀ i, RightAction (H i) (P i)) (hρ : ∀ i, Function.Injective (ρ i).toPerm)
    (v : ∀ i, P i ≃ Fin (b i)) (ps : ∀ i, List (P i))
    (σ : ∀ i, RightAction (H i) (Y i)) (e : ∀ i, Y i ≃ Fin (m i))
    (ys : ∀ i, List (Y i)) (s : ∀ i, List (H i))
    (into : Convert Γ u (fun i => (v i).permCongrHom.toMonoidHom.comp (ρ i).toPerm))
    (out : Convert Γ (fun i => (v i).permCongrHom.toMonoidHom.comp (ρ i).toPerm) u)
    (hm : Num Γ m)
    (hp : Word Γ (fun i => Codec.nat.list.put ((ps i).map fun x => (v i x).val)))
    (hy : Word Γ (fun i => Codec.nat.list.put ((ys i).map fun y => (e i y).val)))
    (hs : PermList Γ (fun i => (s i).map (u i)))
    (ht : PermList Γ (fun i => (s i).map
      ((e i).permCongrHom.toMonoidHom.comp (σ i).toPerm)))

include hρ into out hm hp hy hs ht in
theorem kernel :
    PermList Γ (fun i => ((ρ i).kernelList (σ i) (ps i) (ys i) (s i)).map (u i)) :=
  out.list (fun i => (ρ i).kernelList (σ i) (ps i) (ys i) (s i))
    (kernel_aux (fun i => view (ρ i) (hρ i) (v i)) s σ e ps ys out.degree hm
      hp hy (into.list s hs) ht)

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.SelectionRAM


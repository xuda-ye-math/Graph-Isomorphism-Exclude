module

public import GIMachine.Quartic.Affine.TopOnly.Interface
public import GIMachine.Quartic.Affine.TopOnly.Columns
public import GIMachine.Quartic.Affine.Induced.Numbered
public import GIMachine.Quartic.Affine.Nonprincipal.View

@[expose] public section

/-!
# The ordered section and its reduced kernel

Both operations compute with the paired columns in the affine packet.
A section entry is the first component of the recovered pair. The
kernel is reduced on the original numbered domain.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.TopOnly

open Formula Image GI.Faithful GI.Vector.Affine

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)] [∀ a, DecidableEq (P a)]
    {M : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)}
    (h : Data Γ u x) (v : ∀ a, Descent.View (M a) (u a))
    (f : ∀ a, (M a).G →* Perm (n a)) (hn : Num Γ n)
    (ht : PermList Γ (fun a => (M a).gens.map (f a)))

include h v hn ht

theorem rawKernel :
    PermList Γ (fun a => ((M a).lifts (f a)).kernel.map (u a)) := by
  have hw := Columns.kernel u (fun a => MonoidHom.id (Perm (n a))) f
    (fun a => (M a).gens) h.degree hn h.perms ht
  apply Word.congr hw
  intro a
  dsimp only
  rw [(v a).lifts_eq (f a)]
  rfl

theorem kernel :
    PermList Γ (fun a => ((M a).domain.reduce ((M a).lifts (f a)).kernel).map (u a)) := by
  let l := fun a => ((M a).lifts (f a)).kernel
  let V := fun a => Nonprincipal.searchView (v a)
  have hv : PermList Γ (fun a => (l a).map (V a).act) := by
    apply Word.congr (rawKernel h v f hn ht)
    intro a
    exact congrArg (fun q : (M a).G →* Perm (m a) =>
      (Codec.permutation (m a)).list.put ((l a).map q)) (Nonprincipal.search_act (v a)).symm
  apply Word.congr (Atom.Probe.short V l h.degree hv)
  intro a
  exact congrArg (fun q : (M a).G →* Perm (m a) =>
    (Codec.permutation (m a)).list.put (((V a).D.reduce (l a)).map q))
      (Nonprincipal.search_act (v a))

theorem pick (y : ∀ a, Perm (n a)) (hy : Scan.Table Γ y) :
    Scan.Table Γ (fun a => u a (((M a).lifts (f a)).pick (y a))) := by
  have hw := Columns.pick u (fun a => MonoidHom.id (Perm (n a))) f
    (fun a => (M a).gens) h.degree hn h.perms ht y hy
  apply Word.congr hw
  intro a
  dsimp only
  rw [(v a).lifts_eq (f a)]
  rfl

theorem lift_list (t : ∀ a, (x a).Through (f a))
    (hl : ∀ a z, (t a).lift z = ((M a).lifts (f a)).pick z.val)
    (l : ∀ a, List (f a).range)
    (hw : PermList Γ (fun a => (l a).map (f a).range.subtype)) :
    PermList Γ (fun a => ((l a).map (t a).lift).map (u a)) := by
  let k := fun a => (l a).length
  have hk := Atom.Probe.count (l := l) (f := fun a => (f a).range.subtype) hw
  have hg := Atom.Probe.entries (l := l) (f := fun a => (f a).range.subtype) hw hn
  have hy := pick (M := fun z : Σ a, Fin (k a) => M z.1) (h.liftFin k) (fun z => v z.1)
    (fun z => f z.1) (hn.liftFin k) (ht.liftFin k)
    (fun z => ((l z.1).get z.2).val) hg
  apply Word.congr (Atom.Probe.mapTables (l := l)
    (fun a z => u a (((M a).lifts (f a)).pick z.val)) hk hy)
  intro a
  dsimp only
  rw [List.map_map]
  exact congrArg (Codec.permutation (m a)).list.put (List.map_congr_left fun z _ =>
    congrArg (u a) (hl a z).symm)

end GI.RAM.First.Quartic.Inflation.Affine.TopOnly

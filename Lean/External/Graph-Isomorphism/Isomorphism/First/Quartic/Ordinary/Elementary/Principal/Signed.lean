module

public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Checks
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Action
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Columns
public import GIReduce.Bound.Ordinary.Elementary.Subquotient

@[expose] public section

/-!
# Synchronized generator images on an entry and a leaf

First recover the ambient permutation of every kernel generator.
Then evaluate each action with its own affine chart. The two copies
of the generator list use the same order, including the inverse half.
-/

namespace GI.RAM.First.Image.PermList

open Formula GI.Faithful

theorem signedImages {α : Type} {Γ : Context α} {n : α → ℕ}
    {G : α → Type} [∀ a, Group (G a)] (v : ∀ a, G a →* Perm (n a))
    (s : ∀ a, List (G a)) (hn : Num Γ n) (h : PermList Γ (fun a => (s a).map (v a))) :
    PermList Γ (fun a => (s a ++ (s a).map Inv.inv).map (v a)) := by
  let k := fun a => (s a).length
  have hc := Atom.Probe.count (l := s) (f := fun a => ⇑(v a)) h
  have ht := Atom.Probe.entries (l := s) (f := fun a => ⇑(v a)) h hn
  have hi := Atom.Probe.mapTables (l := s) (fun a g => (v a g)⁻¹) hc
    (ht.inv (hn.liftFin k))
  apply Word.congr (h.append hi)
  intro a
  simp only [List.map_append,List.map_map,Function.comp_def,map_inv]

end GI.RAM.First.Image.PermList

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Data

open Formula Image GI.Faithful GI.Vector.Affine GI.RAM.Quartic GI.FiniteAlgebra
open GI.Abelian.Types

variable {α : Type} {Γ : Context α} {p d m n : α → ℕ} [∀ a, Fact (p a).Prime]
    {P : α → Type} [∀ a, Fintype (P a)]
    {M N : ∀ a, GI.Vector.Affine.Frame.{0,0,0} (p a) (P a) (d a)}
    {u : ∀ a, (M a).G →* Perm (m a)} {x : ∀ a, Job (M a)} (h : Data Γ u x)
    {v : ∀ a, (N a).G →* Perm (n a)} {y : ∀ a, Job (N a)} (r : Data Γ v y)

include h r

variable (c : ∀ a, Descent.View (M a) (u a)) (w : ∀ a, Descent.View (N a) (v a))
    (A : ∀ a, (M a).Source (N a)) (s : ∀ a, List (N a).G)
    (hs : PermList Γ (fun a => (s a).map (v a)))
    (he : PermList Γ (fun a => (N a).gens.map ((u a).comp (A a).embed)))

include c w hs he

set_option maxHeartbeats 600000 in
theorem jointSigned :
    Word Γ (fun a => Elimination.rows
      (paired (M a).coords.endomorphisms (N a).coords.endomorphisms).tests
      (signed (A a).ambient (N a).action (s a))) := by
  let f := fun a => (u a).comp (A a).embed
  let l := fun a => s a ++ (s a).map Inv.inv
  let k := fun a => (l a).length
  have h₁ := TopOnly.Columns.forwardList v f (fun a => (N a).gens) (fun a => (w a).faithful)
    r.degree h.degree r.perms he s (fun _ => id)
    (fun a g => (N a).generated.symm ▸ Subgroup.mem_top g) hs
  have hl : PermList Γ (fun a => (l a).map (f a)) :=
    PermList.signedImages f s h.degree h₁
  have hr : PermList Γ (fun a => (l a).map (v a)) :=
    PermList.signedImages v s r.degree hs
  have hn := Atom.Probe.count (l := l) (f := fun a => ⇑(v a)) hr
  have tx := Atom.Probe.entries (l := l) (f := fun a => ⇑(f a)) hl h.degree
  have ty := Atom.Probe.entries (l := l) (f := fun a => ⇑(v a)) hr r.degree
  let g := fun z : Σ i, Fin (k i) => (l z.1).get z.2
  have hx := (h.liftFin k).actionRow (fun z => c z.1)
    (fun z => (A z.1).embed (g z)) tx
  have hy := (r.liftFin k).actionRow (fun z => w z.1) g ty
  apply Elimination.map_rows (l := l) (fun i => pair (A i).ambient (N i).action) hn
  exact Elimination.joinRows (Γ := Γ.bindFin k)
    (fun z => (M z.1).coords.endomorphisms) (fun z => (N z.1).coords.endomorphisms)
    (fun z => pair (A z.1).ambient (N z.1).action (g z)) hx hy


end GI.RAM.First.Quartic.Inflation.Affine.Data

module

public import Isomorphism.First.Quartic.Ordinary.TableLocal.Interface
public import Isomorphism.First.Alternative.Short.Number.Sum

@[expose] public section

/-!
# Product generators before and after a local split

The new auxiliary list begins with the base generators in their
local action. The old auxiliary generators follow in their original
order. The same computation on the two full lists gives the exact
paired columns used in the reverse lift.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.TableLocal

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

section Product

variable {α : Type} {Γ : Context α} {m n : α → ℕ}
    {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
    (u : ∀ i, G i →* Perm (m i)) (v : ∀ i, H i →* Perm (n i))
    (x : ∀ i, List (G i)) (y : ∀ i, List (H i))
    (hm : Num Γ m) (hn : Num Γ n)
    (hx : PermList Γ (fun i => (x i).map (u i)))
    (hy : PermList Γ (fun i => (y i).map (v i)))

def combined {m n : ℕ} {A B : Type} [Group A] [Group B]
    (f : A →* Perm m) (g : B →* Perm n) : A × B →* Perm (m+n) :=
  (Lift.block m n).comp (f.prodMap g)

include hm hn hx hy

theorem productList : PermList Γ (fun i =>
    (productGenerators (x i) (y i)).map (combined (u i) (v i))) := by
  let k := fun i => (x i).length
  let l := fun i => (y i).length
  have xg := Atom.Probe.entries (l := x) (f := fun i => u i) hx hm
  have yg := Atom.Probe.entries (l := y) (f := fun i => v i) hy hn
  have xh := Atom.Probe.mapTables (l := x) (n := fun i => m i + n i)
    (fun i g => Lift.block (m i) (n i) (u i g,1))
    (Atom.Probe.count (l := x) (f := fun i => u i) hx)
    (ShortRead.block_table (hm.liftFin k) (hn.liftFin k) xg (Scan.Table.identity (hn.liftFin k)))
  have yh := Atom.Probe.mapTables (l := y) (n := fun i => m i + n i)
    (fun i g => Lift.block (m i) (n i) (1,v i g))
    (Atom.Probe.count (l := y) (f := fun i => v i) hy)
    (ShortRead.block_table (hm.liftFin l) (hn.liftFin l) (Scan.Table.identity (hm.liftFin l)) yg)
  apply Word.congr (xh.append yh)
  intro i
  have hp (g : G i) (k : H i) : (u i).prodMap (v i) (g,k) = (u i g,v i k) := rfl
  simp only [productGenerators,List.map_append,List.map_map,combined,Function.comp_def,
    MonoidHom.comp_apply,hp,MonoidHom.inl_apply,MonoidHom.inr_apply,map_one]

end Product

variable {α : Type} {Γ : Context α} {d s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    {R : ∀ i, Numbered (d i) (s i) (G i)} {S : ∀ i, Split (R i)}
    {w : ∀ i, Tables.Question (d i) (G i)}

namespace Visible

variable (h : Visible Γ R S w)

include h

theorem productGens :
    PermList Γ (fun i => (Tables.addAuxiliary (R i) (w i).extra).gens.map
      (Tables.addAuxiliary (R i) (w i).extra).action) :=
  productList (fun i => (R i).action) (fun i => (w i).extra.group.subtype)
    (fun i => (R i).gens) (fun i => (w i).extra.gens) h.degree h.auxiliary h.gens h.extra

theorem tailGens :
    PermList Γ (fun i => (S i).tail.gens.map (S i).tail.action) := by
  apply Word.congr h.small
  intro i
  change _ = (Codec.permutation _).list.put
    (((R i).gens.map (S i).localAction.rangeRestrict).map (S i).localAction.range.subtype)
  rw [List.map_map]
  rfl

theorem localGens :
    PermList Γ (fun i => ((S i).auxiliary (w i).extra).gens.map
      ((S i).auxiliary (w i).extra).group.subtype) := by
  let T := fun i => Tables.addAuxiliary (S i).tail (w i).extra
  have p : PermList Γ (fun i => (T i).gens.map (T i).action) :=
    productList (fun i => (S i).tail.action) (fun i => (w i).extra.group.subtype)
      (fun i => (S i).tail.gens) (fun i => (w i).extra.gens)
      h.localSize h.auxiliary h.tailGens h.extra
  apply Word.congr p
  intro i
  change _ = (Codec.permutation _).list.put
    (((T i).gens.map (T i).action.rangeRestrict).map (T i).action.range.subtype)
  rw [List.map_map]
  rfl

theorem headGens :
    PermList Γ (fun i => (S i).head.gens.map (S i).head.action) := by
  apply Word.congr h.top
  intro i
  change _ = (Codec.permutation _).list.put
    (((R i).gens.map (S i).top.rangeRestrict).map (S i).top.range.subtype)
  rw [List.map_map]
  rfl

end Visible

end GI.Quartic.OrdinaryRAM.TableLocal

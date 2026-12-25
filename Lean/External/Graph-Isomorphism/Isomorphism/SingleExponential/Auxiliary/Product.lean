module

public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Select.Recode
public import GIMachine.Quartic.Affine.Nonprincipal.Direct.Columns
public import GIReduce.Position.Budget.Direct

@[expose] public section

/-!
# Factor retrieval from commuting independent subgroups

The product is supplied through one faithful table, together with
generators of its two factors in the same numbering. A second column
for the first projection suffices to recover the batch factor.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed.Product

open Formula First First.Image GI.Faithful
open First.Quartic.Inflation.Affine First.Quartic.Inflation.Affine.Mixed
open GI.Position GI.Position.Batches EqualizerRAM
open Nonprincipal.Direct

section

variable {S T : Type} [Group S] [Group T] {n : ℕ}
    (u : S →* Perm n) (v : T →* Perm n) (f : S × T →* Perm n)
    (left : ∀ g, f (g,1) = u g) (right : ∀ g, f (1,g) = v g)
    (s : List S) (t : List T)

abbrev fst : S × T →* Perm n := u.comp (MonoidHom.fst S T)

include left right in
theorem whole : (productGenerators s t).map f = s.map u ++ t.map v := by
  rw [productGenerators,List.map_append,List.map_map,List.map_map]
  exact congrArg₂ List.append (List.map_congr_left (fun g _ => left g))
    (List.map_congr_left (fun g _ => right g))

theorem first : (productGenerators s t).map (fst (T := T) u) =
    s.map u ++ t.map (fun _ => (1 : Perm n)) := by
  rw [productGenerators,List.map_append,List.map_map,List.map_map]
  exact congrArg₂ List.append rfl (List.map_congr_left (fun _ _ => map_one u))

theorem injective (hf : Function.Injective f) :
    Function.Injective (pair f (fst (T := T) u)) := by
  intro a b h
  have e := (Factor.view n n).faithful (a₁ := (f a,fst u a)) (a₂ := (f b,fst u b)) h
  exact hf (congrArg Prod.fst e)

end

section

variable {α : Type} {Γ : Context α} {S T : α → Type}
    [∀ i, Group (S i)] [∀ i, Group (T i)] {n : α → ℕ}
    (u : ∀ i, S i →* Perm (n i)) (v : ∀ i, T i →* Perm (n i))
    (f : ∀ i, S i × T i →* Perm (n i))
    (left : ∀ i g, f i (g,1) = u i g) (right : ∀ i g, f i (1,g) = v i g)
    (hs : ∀ i, Function.Injective (f i))
    (s : ∀ i, List (S i)) (t : ∀ i, List (T i))
    (htop : ∀ i, listGroup (s i) = ⊤) (ktop : ∀ i, listGroup (t i) = ⊤)
    (hn : Num Γ n)
    (a : PermList Γ (fun i => (s i).map (u i)))
    (b : PermList Γ (fun i => (t i).map (v i)))

include left right a b in
theorem generators : PermList Γ (fun i => (productGenerators (s i) (t i)).map (f i)) :=
  Word.congr (a.append b) fun i => congrArg (Codec.permutation _).list.put
    (whole _ _ _ (left i) (right i) _ _).symm

include left right a b hs htop ktop hn in
theorem recover : Convert Γ f (fun i => fst (T := T i) (u i)) := by
  let g := fun i => fst (T := T i) (u i)
  let l := fun i => productGenerators (s i) (t i)
  have y : PermList Γ (fun i => (t i).map (fun _ => (1 : Perm (n i)))) :=
    Atom.Probe.mapTables (l := t) (fun _ _ => 1)
      (Atom.Probe.count (l := t) (f := fun i => v i) b)
      (Scan.Table.identity (hn.liftFin fun i => (t i).length))
  have hg : PermList Γ (fun i => (l i).map (g i)) :=
    Word.congr (a.append y) fun i => congrArg (Codec.permutation _).list.put
      (first (u i) (s i) (t i)).symm
  have hf := generators u v f left right s t a b
  have joined := Nonprincipal.Direct.join (f := f) (k := g) l hn hn hf hg
  have re := SelectionRAM.recode f (fun i => pair (f i) (g i)) hs
    (fun i => injective (u i) _ (hs i)) l
    (fun i => BudgetTest.product_top _ _ (htop i) (ktop i)) hn (hn.add hn) hf joined
  refine ⟨hn,?_⟩
  intro β Δ e r he z hz
  exact Nonprincipal.Direct.snd (f := fun i => f (e i)) (k := fun i => g (e i))
    (g := z) (hn.pull e r he) (hn.pull e r he) (re.atPoint e r he z hz)

end
end GI.RAM.Auxiliary.SingleExponential.Mixed.Product

module

public import GIE.Nested.Letters

@[expose] public section

/-! # A sparse tuple code on a product of positions and letters -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

abbrev Tuple (k u : ℕ) := {l : List (Fin u) // l.length ≤ k}

def rename (g : Perm (Fin u)) : Perm (Tuple k u) where
  toFun x := ⟨x.val.map g,by simpa using x.property⟩
  invFun x := ⟨x.val.map g.symm,by simpa using x.property⟩
  left_inv x := Subtype.ext (by simp [Function.comp_def])
  right_inv x := Subtype.ext (by simp [Function.comp_def])

def slots (x : Tuple k u) : Fin x.val.length ↪ Fin (k*u) where
  toFun j := finProdFinEquiv (Fin.castLE x.property j, x.val.get j)
  inj' := fun _ _ e => Fin.ext (congrArg (fun p : Fin k × Fin u => p.1.val)
    (finProdFinEquiv.injective e))

def encode (x : Tuple k u) : Name (k*u) := Finset.univ.map (slots x)

theorem length (x : Tuple k u) : (encode x).card = x.val.length := by
  simp [encode]

theorem injective : Function.Injective (@encode k u) := by
  intro x y e
  have m := congrArg Finset.card e
  rw [length,length] at m
  apply Subtype.ext
  apply List.ext_getElem m
  intro i hi hj
  have a : slots x ⟨i,hi⟩ ∈ encode y := e ▸ Finset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨j,_,eq⟩ := Finset.mem_map.mp a
  have h : (Fin.castLE y.property j, y.val.get j) =
      (Fin.castLE x.property ⟨i,hi⟩, x.val.get ⟨i,hi⟩) := finProdFinEquiv.injective eq
  have r : j = ⟨i,hj⟩ := Fin.ext (congrArg (fun p => p.1.val) h)
  subst j
  exact (congrArg Prod.snd h).symm

def expand (k : ℕ) : Perm (Fin u) →* Perm (Fin (k*u)) where
  toFun g := finProdFinEquiv.permCongr ((Equiv.refl (Fin k)).prodCongr g)
  map_one' := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [Equiv.permCongr_apply]
  map_mul' g h := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨a,b⟩,rfl⟩ := finProdFinEquiv.surjective i
    simp [Equiv.permCongr_apply]

theorem expand_apply (g : Perm (Fin u)) (i : Fin k) (a : Fin u) :
    expand k g (finProdFinEquiv (i,a)) = finProdFinEquiv (i,g a) := by
  simp [expand,Equiv.permCongr_apply]

theorem equivariant (g : Perm (Fin u)) (x : Tuple k u) :
    push (expand k g) (encode x) = encode (rename g x) := by
  have card : (push (expand k g) (encode x)).card = (encode (rename g x)).card := by
    rw [push_card,length,length]
    exact (List.length_map g).symm
  apply Finset.eq_of_subset_of_card_le _ card.ge
  intro i hi
  obtain ⟨a,ha,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp ha
  refine Finset.mem_map.mpr ⟨Fin.cast (List.length_map g).symm j,Finset.mem_univ _,?_⟩
  change finProdFinEquiv (_,_) = expand k g (finProdFinEquiv (_, _))
  rw [expand_apply]
  congr 1
  exact Prod.ext (Fin.ext rfl) (by simp [rename])

end GIE.Tuples

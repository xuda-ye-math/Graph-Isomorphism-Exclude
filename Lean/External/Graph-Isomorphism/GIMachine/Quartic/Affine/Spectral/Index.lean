module

public import GIReduce.Algebra.Finite.ExtensionRows.Tower
public import GIMachine.First.Atom.Prime.Arithmetic

@[expose] public section

/-!
# Coordinates in ordered products of lists

The right coordinate varies fastest. These formulas apply equally to
matrix entries, tensor indices, and generator lists with repetitions.
-/

noncomputable section

namespace GI.RAM.Quartic.Spectral

open Formula Module GI.FiniteAlgebra

section

variable {X Y : Type} (xs : List X) (ys : List Y)

def pairAt (j : Fin (xs.length * ys.length)) : X × Y := (xs.get j.divNat,ys.get j.modNat)

theorem grid :
    (List.finRange (xs.length * ys.length)).map (pairAt xs ys) = xs ×ˢ ys := by
  rw [ExtensionRows.pairs]
  have pair (i : Fin xs.length) (j : Fin ys.length) :
      pairAt xs ys (finProdFinEquiv (i,j)) = (xs.get i,ys.get j) :=
    congrArg (fun z : Fin xs.length × Fin ys.length => (xs.get z.1,ys.get z.2)) (finProdFinEquiv.symm_apply_apply (i,j))
  simp only [pair]
  have hx : (List.finRange xs.length).map xs.get = xs := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  have hy : (List.finRange ys.length).map ys.get = ys := by
    rw [← List.ofFn_eq_map,List.ofFn_get]
  change _ = xs.flatMap (fun x => ys.map fun y => (x,y))
  conv_rhs => rw [← hx,← hy,List.flatMap_map]
  simp only [List.map_map,Function.comp_def]

theorem pair_get (i : Fin (xs ×ˢ ys).length) :
    (xs ×ˢ ys).get i = pairAt xs ys (Fin.cast (List.length_product ..) i) := by
  have e := congrArg (fun l => l[i.val]?) (grid xs ys)
  have h : i.val < (List.finRange (xs.length * ys.length)).length := by
    rw [List.length_finRange,← List.length_product]
    exact i.isLt
  simp only [List.getElem?_map,List.getElem?_eq_getElem h,List.getElem_finRange,
    List.getElem?_eq_getElem i.isLt,Option.map_some] at e
  exact (Option.some.inj e).symm

end

variable {α β : Type} {Γ : Context α} {Δ : Context β} {e : β → α}
    {X Y : α → Type} {xs : ∀ a, List (X a)} {ys : ∀ a, List (Y a)}
    {x : ∀ a, X a} {y : ∀ a, Y a}

def At (Γ : Context α) (xs : ∀ a, List (X a)) (x : ∀ a, X a) :=
  ∃ i : ∀ a, Fin (xs a).length, Num Γ (fun a => (i a).val) ∧ ∀ a, (xs a).get (i a) = x a

namespace At

theorem weaken (h : At Γ xs x) (inc : Inclusion Γ Δ e) :
    At Δ (fun z => xs (e z)) (fun z => x (e z)) := by
  obtain ⟨i,hi,eq⟩ := h
  exact ⟨fun z => i (e z),hi.weaken inc,fun z => eq (e z)⟩

theorem liftFin (h : At Γ xs x) (k : α → ℕ) :
    At (Γ.bindFin k) (fun z => xs z.1) (fun z => x z.1) :=
  h.weaken (e := Sigma.fst) ⟨some,fun _ _ => rfl⟩

theorem pair (h : At Γ xs x) (g : At Γ ys y) (m : Num Γ (fun a => (ys a).length)) :
    At Γ (fun a => xs a ×ˢ ys a) (fun a => (x a,y a)) := by
  obtain ⟨i,hi,ei⟩ := h
  obtain ⟨j,hj,ej⟩ := g
  refine ⟨fun a => Fin.cast (List.length_product ..).symm (finProdFinEquiv (i a,j a)),
    hj.add (m.mul hi),fun a => ?_⟩
  rw [pair_get,Fin.cast_cast,Fin.cast_refl]
  exact (congrArg (fun z : Fin (xs a).length × Fin (ys a).length => ((xs a).get z.1,(ys a).get z.2))
    (finProdFinEquiv.symm_apply_apply (i a,j a))).trans (congrArg₂ Prod.mk (ei a) (ej a))

theorem parts {z : ∀ a, X a × Y a} (h : At Γ (fun a => xs a ×ˢ ys a) z)
    (m : Num Γ (fun a => (ys a).length)) :
    At Γ xs (fun a => (z a).1) ∧ At Γ ys (fun a => (z a).2) := by
  obtain ⟨i,hi,e⟩ := h
  let k := fun a => Fin.cast (List.length_product ..) (i a)
  have d := First.Atom.Prime.divide hi m
  exact ⟨⟨fun a => (k a).divNat,d,fun a => congrArg Prod.fst
    ((pair_get (xs a) (ys a) (i a)).symm.trans (e a))⟩,
    ⟨fun a => (k a).modNat,(hi.sub (m.mul d)).congr fun _ => Nat.mod_eq_sub_mul_div.symm,
      fun a => congrArg Prod.snd ((pair_get (xs a) (ys a) (i a)).symm.trans (e a))⟩⟩

end At
end GI.RAM.Quartic.Spectral


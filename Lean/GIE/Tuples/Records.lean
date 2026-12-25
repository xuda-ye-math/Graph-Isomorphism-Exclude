module

public import GIE.Tuples.Positions

@[expose] public section

/-! # Ordered tuples inside a marked record -/

noncomputable section
namespace GIE.Tuples

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.Quartic
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Columns GIE.Transport GIE.Wire Equiv
open GIE.Records GIE.Records.Weighted

variable {u k c : ℕ}

abbrev Raw (c k u : ℕ) := Fin c × List (Tuple k u)
abbrev Key (c k u : ℕ) := Fin c × Finset (Tuple k u)
abbrev Data (c k u : ℕ) := List (Weighted (Raw c k u))

def key (x : Raw c k u) : Key c k u := (x.1,x.2.toFinset)

def contents (X : Data c k u) := X.map (Weighted.map key)

def action (r : Perm (Fin c)) (g : Perm (Fin u)) : Perm (Key c k u) :=
  (r⁻¹).prodCongr (rename (k := k) g⁻¹).finsetCongr

def flatten (x : Raw c k u) : Nested.Raw c (k*u) := ({x.1},x.2.map encode)

def embed (x : Key c k u) : Nested.Key c (k*u) :=
  ({x.1},x.2.map ⟨encode,injective⟩)

def lower (X : Data c k u) := X.map (Weighted.map flatten)

theorem faithful : Function.Injective (@embed u k c) := by
  intro x y h
  obtain ⟨e,t⟩ := Prod.mk.inj h
  exact Prod.ext (Finset.singleton_injective e) (Finset.map_injective _ t)

theorem direct (X : Data c k u) :
    Nested.content (lower X) = (contents X).map (Weighted.map embed) := by
  rw [Nested.content,lower,contents,Weighted.map_map,Weighted.map_map]
  suffices h : (Nested.key ∘ flatten) = (embed ∘ (@key u k c)) by rw [h]
  funext x
  refine Prod.ext rfl ?_
  ext s
  simp [Nested.key,flatten,key,embed]

theorem commutes (r : Perm (Fin c)) (g : Perm (Fin u)) (x : Key c k u) :
    Nested.change r (expand k g) (embed x) = embed (action r g x) := by
  apply Prod.ext
  · change push r⁻¹ {x.1} = {r⁻¹ x.1}
    simp [push]
  · change move (x.2.map ⟨encode,injective⟩) (expand k g) =
      (x.2.map (rename g⁻¹).toEmbedding).map ⟨encode,injective⟩
    rw [move,relabel,Finset.map_map,Finset.map_map]
    congr 1
    apply Function.Embedding.ext
    intro z
    change push (expand k g)⁻¹ (encode z) = encode (rename g⁻¹ z)
    rw [← map_inv,equivariant]

theorem exact (X Y : Data c k u) (r : Perm (Fin c)) (g : Perm (Fin u)) :
    carries (Nested.content (lower X)) (Nested.content (lower Y)) (Nested.change r (expand k g)) ↔
    carries (contents X) (contents Y) (action r g) := by
  rw [direct,direct]
  exact map_carries _ _ faithful faithful _ _ (commutes r g)

end GIE.Tuples

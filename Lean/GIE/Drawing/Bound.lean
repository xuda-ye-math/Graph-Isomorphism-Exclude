module

public import GIE.Drawing.Lift

@[expose] public section

/-! # Average degree bounds for topological subgraphs -/

noncomputable section
namespace GIE.Drawing

open Finset GIE.Flow GIE.Density
open scoped Classical
variable {V I : Type} {G : SimpleGraph V} {X : Finset V} {E : Finset I}
variable {l r : I → V} {T : I → Finset V} {h : ℕ}

theorem Diagram.bound (d : Diagram G X E l r T) (eg : ExcludesCliqueSubdivision G h)
    (hh : 0 < h) : E.card ≤ 8192*h^2*X.card := by
  let H := graph X E l r
  have ex : ExcludesCliqueSubdivision H h := fun ⟨s⟩ => eg (d.lift s)
  have v := Routes.sparse ex hh univ
  rw [card_univ,Fintype.card_coe] at v
  let A := univ.sigma fun x : ↥X => nbr H univ x
  have eq : A.card = size H univ := card_sigma _ _
  rw [← eq] at v
  let u (i : ↥E) : ↥X := ⟨l i,d.left i i.property⟩
  let w (i : ↥E) : ↥X := ⟨r i,d.right i i.property⟩
  have z (i : ↥E) : H.Adj (u i) (w i) :=
    ⟨fun e => d.distinct i i.property (congrArg Subtype.val e),i,i.property,.inl ⟨rfl,rfl⟩⟩
  let f (i : ↥E) : ↥A := ⟨⟨u i,w i⟩,mem_sigma.mpr
    ⟨mem_univ _,mem_nbr.mpr ⟨mem_univ _,z i⟩⟩⟩
  have k : Function.Injective f := by
    intro i j e
    exact Subtype.ext (d.unique i i.property j j.property
      (congrArg (fun a : ↥A => a.val.fst.val) e) (congrArg (fun a : ↥A => a.val.snd.val) e))
  exact (card_le_card_of_injective k).trans v

end GIE.Drawing

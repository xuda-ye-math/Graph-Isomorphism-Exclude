module

public import GIE.Closure.Update
public import GIE.Arrays.Packing

@[expose] public section

/-! # Polynomial procedures for the two graph closures -/

noncomputable section
namespace GIE.Closure

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GIE.Arrays

variable {c : ∀ i, Fin (n i) → Bits} {A : ∀ i, Fin (n i) → Prop}
  {L : ∀ i, Fin (n i) → Fin (n i) → Bits} {P : ∀ i, Relation (Fin (n i))}

theorem recode {V C D : Type} (c : V → C) (L : V → V → D) (t : ℕ) (A : V → Prop)
    {u : C → Bits} {v : D → Bits} (hu : Function.Injective u) (hv : Function.Injective v) :
    cl c L t A = cl (fun x => u (c x)) (fun x y => v (L x y)) t A := by
  have s : start c A = start (fun x => u (c x)) A := by
    funext x y
    simp [start,hu.eq_iff]
  have k : step L t = step (fun x y => v (L x y)) t := by
    unfold step refine balanced
    simp only [hv.eq_iff]
  rw [cl,cl,final,final,k,s]

def colors (x : Prop × Prop × Bits × Bits) :=
  pair (binary x.1) (pair (binary x.2.1) (pair x.2.2.1 x.2.2.2))

theorem colors_injective : Function.Injective colors := by
  rintro ⟨a,b,c,d⟩ ⟨a',b',c',d'⟩
  simp only [colors,pair_equal,binary_injective.eq_iff,Prod.mk.injEq,imp_self]

variable {G : ∀ i, SimpleGraph (Fin (n i))}

theorem ordinary_mask (hn : Num Γ n) (ht : Num Γ m)
    (hg : Board Γ (fun i => (G i).Adj)) (ha : Mask Γ A) :
    Mask Γ (fun i => ordinary (G i) (m i) (A i)) := by
  have e (i : α) := recode (fun _ => ()) (G i).Adj (m i) (A i)
    (u := fun _ => []) (fun _ _ _ => Subsingleton.elim ..) binary_injective
  simp only [ordinary,e]
  exact compute hn ht (View.make hn (.const _ [])) hg ha

theorem tags (hn : Num Γ n) (hg : Board Γ (fun i => (G i).Adj)) (hl : Grid Γ L) :
    Grid Γ (fun i x y => colors (tag (G i) (L i) x y)) := by
  apply Grid.make hn hn
  let x := fun z : Pos (next n) => z.1.2
  let y := fun z : Pos (next n) => z.2
  have a := (hg.lift n).lift (next n)
  have l := (hl.lift n).lift (next n)
  have b := Truth.same (x := x) (y := y) (ix Γ n) (iy Γ n)
  exact writePair b.write (writePair (a.get (x := x) (y := y) (ix Γ n) (iy Γ n)).write
    (writePair (l.get (x := x) (y := y) (ix Γ n) (iy Γ n))
      (l.get (x := y) (y := x) (iy Γ n) (ix Γ n))))

theorem paired_mask (hn : Num Γ n) (ht : Num Γ m)
    (hg : Board Γ (fun i => (G i).Adj)) (hl : Grid Γ L) (ha : Mask Γ A) :
    Mask Γ (fun i => paired (G i) (L i) (m i) (A i)) := by
  have e (i : α) := recode (fun x => L i x x) (tag (G i) (L i)) (m i) (A i)
    (u := id) Function.injective_id colors_injective
  simp only [paired,e,id]
  have c : View Γ (fun i x => L i x x) := View.make hn
    ((hl.lift n).get (x := Sigma.snd) (y := Sigma.snd) (Num.finIndex Γ n) (Num.finIndex Γ n))
  exact compute hn ht c (tags hn hg hl) ha

end GIE.Closure

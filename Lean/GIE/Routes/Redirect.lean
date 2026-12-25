module

public import GIE.Routes.FreeEnd

@[expose] public section

/-! # Rerouting at the last contact costs at most one extra edge -/

noncomputable section
namespace GIE.Routes

open Finset GIE.Flow GIE.Packing GIE.Density
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {A B D U : Finset V} {x y z : V}
variable {M : Finset (Finset V)}
variable {I : Type} {a : I ↪ V} {f : I → Line G} {i j r : I} {p q : Line G}
variable [Fintype I]

structure Bypass (U : Finset V) (M : Finset (Finset V)) (a : I ↪ V)
    (f : I → Line G) (j i : I) (p : Line G) : Prop where
  good : Line.Valid U M (a i) p
  fresh : unused f p.dest
  clear : ∀ r, r ≠ i → p.disjoint (f r)
  price : p.cost M ≤ (f i).cost M + 1
  shorter : i ≠ j → p.cost M ≤ (f i).cost M
  origin : i ≠ j → (f i).cost M ≤ p.cost M → Line.prior M (f i) (f j).dest

theorem Optimal.bypass (s : Optimal U M a f) (w : Bags G U M)
    (b : B ∈ M) (u : unused f B) (e : (quotient G).Adj (f j).dest B) :
    ∃ i p, Bypass U M a f j i p := by
  obtain ⟨x,hx,y,hy,l⟩ := e.2
  have d := (s.path j).bag
  obtain ⟨t,m⟩ := w.solid _ d x hx _ (s.path j).endAt
  obtain ⟨i,z,r,g,k,v⟩ := closest s.toFamily t m ⟨j,(f j).walk.end_mem_support⟩
  obtain ⟨p,a,c,h,clip⟩ := (s.path i).truncate w d r (k _ g.end_mem_support)
  subst z
  obtain ⟨q,fq,z,small,sub⟩ := finish a w d b g k l hy
  have less := clip.save
  have o (m : i ≠ j) : (f i).dest ≠ p.dest := by rw [c]; exact (s.sep m).1
  refine ⟨i,q,z,by rw [fq]; exact u,?_,by omega,?_,?_⟩
  · intro t ne x h
    rcases sub x h with e|e|e
    · exact (s.sep ne.symm).2 _ (clip.sub e)
    · exact v _ ne _ e
    · exact fun k => s.avoid w b u t ⟨_,k,e.symm ▸ hy⟩
  · intro m
    have a := clip.strict (o m)
    omega
  · intro m h
    rw [← c]
    exact clip.origin (o m) (h.trans small)

theorem unused_neighbor [DecidableEq V] {k : ℕ} (s : Family U M a f) (w : Thick G U k M)
    (n : Fintype.card I = k) (j : I) :
    ∃ B ∈ M, unused f B ∧ (quotient G).Adj (f j).dest B := by
  let A := (f j).dest
  let X := univ.image fun i => (f i).dest
  have h : X.card ≤ k := card_image_le.trans_eq (card_univ.trans n)
  have p : 0 < k := n ▸ Fintype.card_pos_iff.mpr ⟨j⟩
  have r := w.rich A (s.path j).bag A (s.path j).bag
  rw [inter_self] at r
  obtain ⟨B,a,m⟩ := exists_mem_notMem_of_card_lt_card ((show X.card < 2*k by omega).trans_le r)
  obtain ⟨b,l⟩ := mem_nbr.mp a
  exact ⟨_,b,fun i e => m (mem_image.mpr ⟨i,mem_univ _,e⟩),l⟩

end GIE.Routes

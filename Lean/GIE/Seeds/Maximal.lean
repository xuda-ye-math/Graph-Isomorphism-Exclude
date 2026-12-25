module

public import GIE.Seeds.Region

@[expose] public section

/-! # One deletion sees every other block from a single component -/

noncomputable section
namespace GIE.Seeds

open Finset GIE.Flow GIE.Packing GIE.Pieces GIE.Closure GIE.Saturation GIE.Trees
open scoped Classical
variable {n : ℕ} {x y z u v w a b : Fin n} {D E F S U A B : Finset (Fin n)}

namespace Setup

variable (P : Setup n)

variable {P}

/-- A small rim cannot separate any other block. This is the ingredient
from Neuen's Lemma 4.19 that we need for a single maximal component. -/
theorem Component.full (s : P.Component D S) (d : D ∈ P.blocks)
    (e : E ∈ P.blocks) (u : x ∈ E) (v : x ∈ S) : E ⊆ S := by
  have j := P.disjoint d e (fun k => disjoint_left.mp s.away (k.symm ▸ u) v)
  obtain ⟨a,_,rfl⟩ := P.represent.mp e
  let p := P.palette a
  intro y z
  have b : p.closed x := P.fixed_iff.mpr u
  have c : p.closed y := P.fixed_iff.mpr z
  apply p.intact ((s.small d).trans_le P.ht') _ _ (P.conn _ _ b.1 c.1) b v c
  · exact fun i q f => disjoint_left.mp j (mem_filter.mp f).1 (P.fixed_iff.mp q)
  · intro i l w f g
    rcases s.next _ l w ⟨s.sub _ l,f,g⟩ with z|z
    · exact mem_union_right _ (mem_filter.mpr ⟨z,i,l,g.symm⟩)
    · exact mem_union_left _ z

theorem Component.enlarge (s : P.Component D S) (d : D ∈ P.blocks)
    (e : E ∈ P.blocks) (miss : Disjoint E S) (ne : D ≠ E) :
    ∃ U, P.Component E U ∧ S ⊂ U := by
  obtain ⟨x,l,y,r,g⟩ := s.touches d
  obtain ⟨U,m,u⟩ := P.component E (s.sub y r) (disjoint_right.mp miss r)
  have z : x ∈ U := (m.next y u x ⟨s.sub _ r,(P.identify d l).1,g.symm⟩).resolve_left
    (disjoint_left.mp (P.disjoint d e ne) l)
  refine ⟨U,m,(ssubset_iff_of_subset ?_).mpr ⟨x,z,disjoint_left.mp s.away l⟩⟩
  intro w h
  have q := s.path y r w h
  clear h
  induction q with
  | refl => exact u
  | @tail i j p f ih =>
    have v := s.stays r (p.tail f)
    exact (m.next i ih j f.1).resolve_left (disjoint_right.mp miss v)

variable (P)

theorem central :
    ∃ D ∈ P.blocks, ∃ S, P.Component D S ∧ ∀ E ∈ P.blocks, E ≠ D → E ⊆ S := by
  let K := univ.filter fun S => ∃ D ∈ P.blocks, P.Component D S
  have l : K.Nonempty := by
    obtain ⟨E,e,q⟩ := P.other
    obtain ⟨x,h⟩ := P.exists_in e
    obtain ⟨S,s,_⟩ := P.component _ (P.identify e h).1 (disjoint_left.mp (P.disjoint e P.base q) h)
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,_,P.base,s⟩⟩
  obtain ⟨S,h,k⟩ := exists_max_image K Finset.card l
  obtain ⟨D,d,s⟩ := (mem_filter.mp h).2
  refine ⟨D,d,S,s,fun E e u => ?_⟩
  by_contra a
  have miss := disjoint_left.mpr (show ∀ ⦃x⦄, x ∈ E → x ∉ S from
    fun _ v w => a (s.full d e v w))
  obtain ⟨U,z,t⟩ := s.enlarge d e miss u.symm
  exact (k U (mem_filter.mpr ⟨mem_univ _,_,e,z⟩)).not_gt (card_lt_card t)

end Setup

end GIE.Seeds

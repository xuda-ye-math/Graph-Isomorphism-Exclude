module

public import GITheory.Table.Fixed.Alternating.Candidates
public import GITheory.Table.Fixed.Alternating.Test
public import GITheory.Table.Fixed.Alternating.Presentation
public import GITheory.Group.Services.Search.Quotient

@[expose] public section

/-!
# Locating and lifting the first three-cycle

First try the given generators and their pairwise commutators. The
general search is reached only when this short list fails. Its actual
list length is returned for accounting. In particular the absolute
exponent from the cutoff argument appears only in a proof.
-/

namespace GI.Tables.Fixed.Recognition

open GI.Service GI.Tables.Label.Decode

variable {G X : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    {d s : ℕ} (D : Domain G X) (l : List G) (hl : listGroup l = ⊤)

def trials := l ++ NormalList.commutators l l

omit [DecidableEq G] in
theorem trials_length : (trials l).length = l.length + l.length * l.length := by
  rw [trials,List.length_append,NormalList.commutators_length]

structure Found (G : Type) [Group G] (d n : ℕ) where
  marker : G
  listed : ℕ
  bound : listed ≤ listingBound d n
  triple : ∀ (v : ℕ), 9 ≤ v → v ≤ d → ∀ e : G ≃* Alt v, (e marker).val.IsThreeCycle

def locate (hm : ∃ v, 9 ≤ v ∧ v ≤ d ∧ Nonempty (G ≃* Alt v)) :
    Found G d (Fintype.card X) := by
  have : Finite G := Finite.of_injective _ D.faithful
  have h : Model G d := by
    obtain ⟨v,hv,hd,hf⟩ := hm
    exact ⟨Fin v,inferInstance,inferInstance,by rw [Fintype.card_fin]; omega,
      by rw [Fintype.card_fin]; exact hd,hf⟩
  let w := degree D l hl h
  let p := test l w.val d (D.order l)
  have he {v : ℕ} (hv : 9 ≤ v) (e : G ≃* Alt v) : w.val = v :=
    (degree_eq D l hl h (Y := Fin v) (by rw [Fintype.card_fin]; omega) e).trans
      (Fintype.card_fin _)
  have ht (g : G) (hg : p g = true) (v : ℕ) (hv : 9 ≤ v) (_ : v ≤ d) (e : G ≃* Alt v) :
      (e g).val.IsThreeCycle := by
    rw [show p = test l w.val d (D.order l) from rfl,he hv e,order_eq D l hl] at hg
    exact sound l hl hv e g hg
  match hx : (trials l).find? p with
  | some g => exact ⟨g,0,Nat.zero_le _,ht g (List.find?_some hx)⟩
  | none =>
    let c := candidates D l hl d h
    have hu : ∃ g ∈ c.data, p g = true := by
      obtain ⟨v,hv,hd,⟨e⟩⟩ := hm
      obtain ⟨g,hg,hg'⟩ := c.hits (Fin v) (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; exact hd) e
      refine ⟨g,hg,?_⟩
      rw [show p = test l w.val d (D.order l) from rfl,he hv e,order_eq D l hl]
      exact accepts l hl hv hd e g hg'
    let a := pick c.data (fun g => p g = true) hu
    exact ⟨a.val,c.data.length,c.bound,ht a.val a.property.2⟩

namespace Presentation

variable {A T : Type} [Group A] [Group T] (y : Presentation s d A T)

include y in
theorem simple : IsSimpleGroup T := by
  obtain ⟨v,hv,_,⟨e⟩⟩ := y.model
  have := alternatingGroup.isSimpleGroup (show 5 ≤ Nat.card (Fin v) by rw [Nat.card_fin]; omega)
  exact e.isSimpleGroup

structure Result where
  hit : y.Hit
  listed : ℕ
  bound : listed ≤ listingBound d s

def search : y.Result := by
  letI := y.eqA
  have := y.simple
  let E := y.domain.expose y.gens y.generated y.project y.onto y.low y.kernel
  have hm : ∃ v, 9 ≤ v ∧ v ≤ d ∧ Nonempty (E.A ≃* Alt v) := by
    obtain ⟨f,_⟩ := E.simple
    obtain ⟨v,hv,hd,⟨e⟩⟩ := y.model
    exact ⟨v,hv,hd,⟨f.trans e⟩⟩
  let w := locate E.domain E.gens E.generated hm
  refine ⟨⟨E.lift w.marker,?_⟩,w.listed,w.bound.trans ?_⟩
  · obtain ⟨f,hf⟩ := E.simple
    obtain ⟨v,hv,hd,⟨e⟩⟩ := y.model
    refine ⟨v,hv,hd,e,?_⟩
    rw [hf]
    exact w.triple v hv hd (f.trans e)
  · have he := E.degree.trans_eq (Fintype.card_fin s)
    exact Nat.add_le_add_left (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ he) _) _

end Presentation
end GI.Tables.Fixed.Recognition

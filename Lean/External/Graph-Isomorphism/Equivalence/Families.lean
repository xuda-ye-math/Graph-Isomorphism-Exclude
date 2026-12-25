module

public import Equivalence.Classical
public import Equivalence.Suzuki
public import Equivalence.Twist
public import Equivalence.Ree.Small
public import Equivalence.Ree.Large

@[expose] public section

/-!
# Coverage of the graph-theoretic classification interface

The implication proved here accepts the Tau Ceti statement as a variable.
It does not call the final classification theorem. For each simple group,
first use AxiomMath's conversion to its catalogue, then supply the actual
matrix or presentation witness required by the graph proof.
-/

namespace GI.Equivalence

open Simple
open _root_.CFSG.Blueprint _root_.CFSG.Open

variable {T : Type} [Group T]

theorem exceptional (h : ExceptionalRep T) :
    SuzukiFamily.{0,0} T ∨ SmallRee.{0,0} T ∨ LargeRee.{0,0} T ∨
    SplitExceptional.{0,0} T ∨ DiagramExceptional.{0,0} T := by
  rcases h with ⟨t,p,f,ht,hm⟩ | ⟨t,p,f,ht,hm⟩ | ⟨p,f,hm⟩
  · right; right; right
    simp only [chevalleyExceptionalTags, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (split (τ := .G2) (by decide) hm.2)
    · exact Or.inl (split (τ := .F4) (by decide) hm.2)
    · exact Or.inl (split (τ := .E6) (by decide) hm.2)
    · exact Or.inl (split (τ := .E7) (by decide) hm.2)
    · exact Or.inl (split (τ := .E8) (by decide) hm.2)
    · exact Or.inr (twisted (t := .E6) hm.1.1 hm.1.2.1 hm.2)
    · exact Or.inr (twisted (t := .D4) hm.1.1 hm.1.2.1 hm.2)
  · right
    simp only [reeTitsTags, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Or.inl (Ree.small hm)
    · exact Or.inr (Or.inl (Ree.large hm))
    · exact Or.inr (Or.inl (Ree.tits hm))
  · exact Or.inl (suzuki hm)

theorem listed_of_catalog [IsSimpleGroup T] (h : Catalog T) : Listed T := by
  rcases h with hp | ha | hc | he | hs
  · exact Or.inl hp
  · exact Or.inr (Or.inl ha)
  · rcases cyclic_or_perfect T with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl (classical hc)))
  · right; right; right
    rcases exceptional he with h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · right; right; right; right; right; right; right; right
    exact sporadic hs

/-- Classification in the upstream convention suffices for every local family. -/
theorem of_classification (h : TauCeti.ClassificationStatement.{0}) : GI.CFSG :=
  cfsg_iff_listed.mpr fun T _ _ _ => listed_of_catalog (catalog h T)

end GI.Equivalence

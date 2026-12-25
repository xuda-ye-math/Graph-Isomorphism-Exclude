module

public import GITheory.Auxiliary.SingleExponential.Central.Parity
public import GITheory.Auxiliary.SingleExponential.Forest.Series
public import GITheory.Group.Simple.Power

@[expose] public section

/-!
# Peeling a normal power of large alternating groups

The input to one step is a normal power with numbered factors. Its
canonical complement permits only the identity and a fixed transposition
as local relabellings. The complement has smaller order and inherits the
series from the quotient.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Forest Subgroup

structure Layer (A : Type) [Group A] where
  N : Subgroup A
  [normal : N.Normal]
  nontrivial : N ≠ ⊥
  I : Type
  [finite : Finite I]
  [inhabited : Nonempty I]
  n : ℕ
  large : 1024 ≤ n
  e : N ≃* (I → alternatingGroup (Fin n))

attribute [instance] Layer.normal Layer.finite Layer.inhabited

namespace Layer

variable {A : Type} [Group A] (L : Layer A)

abbrev T := alternatingGroup (Fin L.n)

theorem letters : 1024 ≤ Nat.card (Fin L.n) := by
  rw [Nat.card_fin]
  exact L.large

instance simple : IsSimpleGroup L.T :=
  alternatingGroup.isSimpleGroup ((by decide : 5 ≤ 1024).trans L.letters)

instance perfect : Group.IsPerfect L.T :=
  Alternating.perfect ((by decide : 5 ≤ 1024).trans L.letters)

def a : Fin L.n := ⟨0,(by decide : 0 < 1024).trans_le L.large⟩

def b : Fin L.n := ⟨1,(by decide : 1 < 1024).trans_le L.large⟩

theorem distinct : L.a ≠ L.b := fun h => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val h)

def K := reduced L.e (parity L.a L.b)

theorem complement : L.N.IsComplement' L.K :=
  have hx := (by decide : 7 ≤ 1024).trans L.letters
  Central.complement L.e _ (trivial L.distinct hx) (adjust L.distinct hx)

theorem transition_mem (k : L.K) (i : L.I) :
    transition (Simple.conjugation L.e k.val) i ∈ parity L.a L.b := k.property i

variable [Finite A]

theorem series (h : Series A) : Series L.K :=
  (h.image _ (QuotientGroup.mk'_surjective L.N)).transport L.complement.symm.QuotientMulEquiv

theorem smaller : Nat.card L.K < Nat.card A := by
  have h : L.K ≠ ⊤ := fun e => L.nontrivial (isComplement'_top_right.mp (e ▸ L.complement))
  have := Subgroup.card_lt_of_lt (lt_top_iff_ne_top.mpr h)
  rwa [Subgroup.card_top] at this

theorem exists_of_series [Nontrivial A] (h : Series A) : Nonempty (Layer A) := by
  obtain ⟨N,hn,_,hm⟩ := exists_minimalNormal (⊤ : Subgroup A) top_ne_bot
  have : Nontrivial N := N.nontrivial_iff_ne_bot.mpr hm.nontrivial
  have hs := h.normal N
  have := hs.perfect
  obtain ⟨T,_,_,_,_,I,_,hi,⟨e⟩⟩ := hm.power (Group.IsPerfect.not_isMulCommutative N)
  let i := Classical.choice hi
  let f := (Pi.evalMonoidHom (fun _ : I => T) i).comp e.toMonoidHom
  have hf : Function.Surjective f := by
    intro t
    exact ⟨e.symm (fun _ => t),congrFun (e.apply_symm_apply _) i⟩
  obtain ⟨n,hlarge,⟨u⟩⟩ := Series.simple.mp (hs.image f hf)
  exact ⟨{
    N := N
    nontrivial := hm.nontrivial
    I := I
    n := n
    large := hlarge
    e := e.trans (MulEquiv.arrowCongr (Equiv.refl I) u)
  }⟩

end Layer

end GI.Auxiliary.SingleExponential.Central

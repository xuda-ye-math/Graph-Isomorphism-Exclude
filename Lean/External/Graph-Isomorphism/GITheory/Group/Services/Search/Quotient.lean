module

public import GITheory.Group.Services.Search.Denominator

@[expose] public section

/-!
# A simple subnormal element in an arbitrary permutation quotient

Compute the action on the orbits of the denominator. If its kernel is
exactly the denominator we have a faithful model. Otherwise the
point stabilizer in that kernel maps onto a nontrivial normal subgroup
of the current image. Recurse on the complement of the chosen point.

The target homomorphism is used only by the proofs. No decisions in
the abstract quotient and no enumeration of quotient elements are
required.
-/

namespace GI.Service.Domain

open Subgroup

def exposeAux {G T X : Type} [Group G] [Group T] [Fintype X] [DecidableEq X] [DecidableEq G]
    (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (φ : G →* T) (hne : φ.ker ≠ ⊤) (hr : φ.range.IsSubnormal)
    (t : List G) (ht : listGroup t = φ.ker) :
    (k : ℕ) → Fintype.card X < k → Exposure φ (Fintype.card X)
  | 0, h => False.elim ((Nat.not_lt_zero _) h)
  | k+1, h => by
    let P := D.orbits φ t ht
    let u := P.kernel s
    have hu : listGroup u = D.orbitKernel φ := P.kernel_eq s hs
    match he : D.outside u t with
    | none =>
      have hl := D.outside_none _ _ he
      rw [hu,ht] at hl
      exact P.exposure s hs φ hne hr (le_antisymm hl (D.ker_le_orbitKernel φ))
    | some g =>
      have hg := D.outside_some _ _ he
      rw [hu,ht] at hg
      have hn : ¬ D.orbitKernel φ ≤ φ.ker := fun hi => hg.2 (hi hg.1)
      have : Nontrivial G := ⟨⟨g,1,fun h => hg.2 (h.symm ▸ φ.ker.one_mem)⟩⟩
      have := D.nontrivial
      let x := D.first
      let A := D.fixedKernel φ x
      have hs' : listGroup (D.fix x u) = A := by rw [D.fix_eq,hu]
      let v := fullList A (D.fix x u) hs'
      have hlt : Fintype.card {y // y ≠ x} < Fintype.card X :=
        Fintype.card_subtype_lt (not_not.mpr rfl)
      let E := exposeAux (D.puncturedKernel φ x) v (fullList_eq _ _ _) (φ.comp A.subtype)
        (D.fixedKernel_ne φ hn x) (D.fixedKernel_subnormal φ hr x)
        (D.denominator φ x t ht) (D.denominator_eq φ x t ht) k
        (hlt.trans_le (Nat.le_of_lt_succ h))
      exact E.promote hlt.le

variable {G T X : Type} [Group G] [Group T] [Fintype X] [DecidableEq X] [DecidableEq G]
    [Nontrivial T] (D : Domain G X) (s : List G) (hs : listGroup s = ⊤)
    (φ : G →* T) (hφ : Function.Surjective φ) (t : List G) (ht : listGroup t = φ.ker)

def expose : Exposure φ (Fintype.card X) :=
  D.exposeAux s hs φ (by
    intro he
    obtain ⟨a,ha⟩ := exists_ne (1 : T)
    obtain ⟨g,rfl⟩ := hφ a
    exact ha (MonoidHom.mem_ker.mp (he.symm ▸ mem_top g)))
    (by rw [MonoidHom.range_eq_top_of_surjective _ hφ]; exact IsSubnormal.top)
    t ht (Fintype.card X + 1) (Nat.lt_succ_self _)

def atom : {g : G // SimpleAt (φ g)} := (D.expose s hs φ hφ t ht).atom

end GI.Service.Domain

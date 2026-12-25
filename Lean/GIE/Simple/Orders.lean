module

public import GIE.Simple.Local

@[expose] public section

/-! # A complete ordering of one block detects a missing local permutation -/

noncomputable section
namespace GIE.Descent.Gap

open GI GI.FiniteAlgebra.Transport GIE.Labels GI.LogSquared
open GI.LogSquared.QuotientChief GIE.Machine
open scoped Classical

open GI.RAM.First.Affine.Chart Equiv
open GIE.Tuples (Tuple rename)

variable {q : Gap} {u k : ℕ}
open GI.Tables.Label GI.Tables.Label.Columns
variable {T : Type} [Group T] {r : ℕ}

def orderBlock (i : Fin r) (v : Perm (Fin u)) : Tuple u (r*u) :=
  ⟨List.ofFn fun x => tag i (v x),by simp⟩

theorem order_eq {i j : Fin r} {v w : Perm (Fin u)}
    (e : orderBlock i v = orderBlock j w) (x : Fin u) : i = j ∧ v x = w x := by
  have h := List.ofFn_injective (show (List.ofFn fun a => tag i (v a)) =
    List.ofFn fun a => tag j (w a) from congrArg Subtype.val e)
  exact Prod.mk.inj (finProdFinEquiv.injective (congrFun h x))

namespace Chart

variable [IsSimpleGroup T] [Group.IsPerfect T] (c : Chart q r T)
variable [DecidableEq T] (A : Alphabet T u)

def probe (i : Fin r) : Probe q :=
  ⟨r*u,u,(points c A).toPerm,orderBlock i (1 : Perm (Fin u)),r*q.scale^14⟩

theorem ordered_image (i : Fin r) (g : q.R) :
    rename ((points c A).toPerm g) (orderBlock i (1 : Perm (Fin u))) =
      orderBlock (dest c A i g⁻¹) (move c A i g⁻¹) := by
  apply Subtype.ext
  simp [rename,orderBlock,Function.comp_def,at_point]

theorem order_small (i : Fin r) (h : Nat.card (localGroup c A i) ≤ q.scale^14) :
    (probe c A i).short := by
  let f (p : Fin r × localGroup c A i) :=
    orderBlock p.1 (move c A i (rep c A i p.1) * p.2.val)
  apply Probe.small _ (Finset.univ.image f)
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ,Fintype.card_prod,Fintype.card_fin,← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_left _ h
  · intro g hg
    obtain ⟨z,hz⟩ := local_move c A i _ (q.P.inv_mem hg)
    refine Finset.mem_image.mpr ⟨(dest c A i g⁻¹,z),Finset.mem_univ _,?_⟩
    exact (congrArg (orderBlock (dest c A i g⁻¹)) hz.symm).trans (ordered_image c A i g).symm

theorem order_present (i : Fin r) (h : Nat.card (localGroup c A i) ≤ q.scale^14)
    (t : ¬ hit (probe c A)) (v : T) : A.perm (MulAut.conj v) ∈ localGroup c A i := by
  by_contra he
  apply t
  refine ⟨i,Probe.complete _ (order_small c A i h) ?_⟩
  obtain ⟨g,hg⟩ := onto c (fun _ => v⁻¹)
  refine ⟨g.val⁻¹,?_⟩
  intro p hp e
  change rename ((points c A).toPerm g.val⁻¹) (orderBlock i 1) =
    rename ((points c A).toPerm p) (orderBlock i 1) at e
  rw [ordered_image,ordered_image,inv_inv] at e
  have y : action c g.val = MulAut.conj (fun _ => v⁻¹) := (inner c g).trans (congrArg _ hg)
  have a : dest c A i g.val = i := Factors.target_inner _ _ A.nt _ _ y _
  have b : move c A i g.val = A.perm (MulAut.conj v) := by
    rw [move,spin,Factors.transport_inner _ _ _ _ _ y,inv_inv]
  rw [a,b] at e
  obtain ⟨_,x,_⟩ := A.visible
  exact he ⟨p⁻¹,q.P.inv_mem hp,(order_eq e x).1.symm,Perm.ext fun z => (order_eq e z).2.symm⟩

end Chart

end GIE.Descent.Gap

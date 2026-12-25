module

public import GIReduce.Abelian.Types.ListSites

@[expose] public section

/-!
# Explicit numberings on both copied domains

The permutation actions use only the numbered top and the enumerated
incidences. The labels and original point lists may occur in any order.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} (D : L.LocalPoints X) [Finite V]

namespace Scan

variable {D} (r : D.Scan) [DecidableEq X] [DecidableEq (Index ρ H)]
    (labels : List (Index ρ H)) (hn : labels.Nodup) (hf : ∀ i, i ∈ labels)

def indexOf {Y : Type*} [DecidableEq Y] (ys : List Y) (h : ys.Nodup)
    (hy : ∀ y, y ∈ ys) : Y ≃ Fin ys.length where
  toFun y := ⟨_,List.idxOf_lt_length_of_mem (hy y)⟩
  invFun := ys.get
  left_inv _ := List.idxOf_get _
  right_inv i := Fin.ext (List.get_idxOf h i)

def siteNumber (a : Index ρ H) : D.Site a ≃ Fin (r.site a).length := by
  let _ : DecidableEq (D.Site a) := by unfold Site; infer_instance
  exact indexOf (r.site a) (r.site_nodup a) (r.site_full a)

def number : D.Carrier ≃ Fin (r.carriers labels).length := by
  let _ := Function.Injective.decidableEq D.forget_injective
  exact indexOf _ (r.carriers_nodup labels hn) (r.carriers_full labels hf)

omit [DecidableEq (Index ρ H)] in
theorem site_length (a : Index ρ H) : (r.site a).length = Nat.card (D.Site a) :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (r.siteNumber a).symm)

include hn hf in
theorem total_length : (r.carriers labels).length = Nat.card D.Carrier :=
  (Nat.card_fin _).symm.trans (Nat.card_congr (r.number labels hn hf).symm)

variable {Q : Type*} [Group Q] [H.Normal] (p : Projection H Q) (hs : Semisimple ρ H)
    {m : ℕ} (u : Q →* Equiv.Perm (Fin m))

def blocks : (Fin m ⊕ D.Carrier) ≃ Fin (m + (r.carriers labels).length) :=
  ((Equiv.refl _).sumCongr (r.number labels hn hf)).trans finSumFinEquiv

def presentation : p.synchronized ρ →* Equiv.Perm (Fin (m + (r.carriers labels).length)) :=
  (r.blocks labels hn hf).permCongrHom.toMonoidHom.comp (D.present p hs u)

def child (a : Index ρ H) : stabilizer a →* Equiv.Perm (Fin (m + (r.site a).length)) :=
  (((Equiv.refl _).sumCongr (r.siteNumber a)).trans finSumFinEquiv).permCongrHom.toMonoidHom.comp
    (D.direct p hs u a).toPerm

theorem ker_presentation : (r.presentation labels hn hf p hs u).ker =
    (D.present p hs u).ker := by
  ext z
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,presentation,MonoidHom.comp_apply,← map_one
    (r.blocks labels hn hf).permCongrHom.toMonoidHom]
  exact (r.blocks labels hn hf).permCongrHom.injective.eq_iff

omit [DecidableEq (Index ρ H)] in
theorem ker_child (a : Index ρ H) : (r.child p hs u a).ker = (D.direct p hs u a).toPerm.ker := by
  let e := ((Equiv.refl (Fin m)).sumCongr (r.siteNumber a)).trans finSumFinEquiv
  ext z
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,child,MonoidHom.comp_apply,← map_one e.permCongrHom.toMonoidHom]
  exact e.permCongrHom.injective.eq_iff

end Scan

end LocalPoints

end GI.Abelian.Types.Layer

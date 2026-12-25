module

public import GITheory.Auxiliary.SingleExponential.Central.Placed

@[expose] public section

/-!
# Extending the representation from the complement

The representation on the complement is tensored with the action on
the new positions. Conjugation of a simple generator gives the
displayed generator in the destination factor or its inverse. These
identities suffice for assembly on the whole group.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Layer

variable {A : Type} [Group A] (L : Layer A)

variable {F G E R : Type} [Field F] [DecidableEq F] [Group G] [Group E]
    [Fintype R] [DecidableEq R] (D : Extension F E G) (f : A →* G)

omit [DecidableEq F] in
theorem item_motion (k : L.K) (i : L.I) (g x y : E) (C : GL R F)
    (U V : GL (Index (Fin L.n)) F) (h : Factor.moves g (L.mode k i) x y U V) :
    MulAut.conj (D.pair g (Tensor.two (L.permutation F k,C))) (D.pair x (L.place R i U)) =
      D.pair y (L.place R (L.positions k i) V) := by
  rw [MulAut.conj_apply,D.pair_inv,D.pair_mul,D.pair_mul,← MulAut.conj_apply,h.1,
    ← MulAut.conj_apply]
  apply congrArg (D.pair y)
  change MulAut.conj _ (Tensor.left R (Tensor.slot i U)) = _
  rw [Tensor.two_conj]
  exact congrArg (Tensor.left R) (Tensor.conjugate (L.positions k)
    (fun j => turning (L.mode k j)) i U V h.2)

variable (r : L.K →* D.Class R) (hr : (D.down R).comp r = f.comp L.K.subtype)

include hr in
theorem compatible (s : L.I → L.T →* D.Class (L.Basis × R))
    (hs : ∀ i j, s i (cycle L.distinct j) = L.item D f R i j)
    (k : L.K) (i : L.I) (j : L.Points) :
    MulAut.conj (D.combine (L.permutation F) r k) (s i (cycle L.distinct j)) =
      s (L.positions k i) (L.mode k i (cycle L.distinct j)) := by
  let B := L.factor D f i
  let C := L.factor D f (L.positions k i)
  obtain ⟨g,hg⟩ := D.onto (f k.val)
  obtain ⟨M,hM⟩ := D.exists_matrix (r k) g (hg.trans (DFunLike.congr_fun hr k).symm)
  have he (y) : MulAut.conj (D.p g) (f (L.embed i y)) =
      f (L.embed (L.positions k i) (L.mode k i y)) := by rw [hg,← conjugate,L.travel]
  change MulAut.conj (D.tensor (L.permutation F k) (r k)) _ = _
  rw [← hM,D.tensor_pair,hs]
  have hu := L.transition_mem k i
  change L.mode k i ∈ parity L.a L.b at hu
  rcases B.transported C L.enough g (L.mode k i) hu he j with ⟨ht,hm⟩ | ⟨ht,hm⟩
  · rw [ht,MulAut.one_apply,hs]
    exact L.item_motion D k i g _ _ M _ _ hm
  · rw [ht,flip_cycle,map_inv,hs,item,item,D.pair_inv,← map_inv]
    exact L.item_motion D k i g _ _ M _ _ hm

include hr in
theorem representation :
    ∃ t : A →* D.Class (L.Basis × R), (D.down _).comp t = f ∧
      (∀ i j, t (L.generator i j) = L.item D f R i j) ∧
      ∀ k : L.K, t k.val = D.combine (L.permutation F) r k := by
  choose s hs using fun i => L.item_action (R := R) D f i
  obtain ⟨t,ht,hk⟩ := L.assemble s (D.combine (L.permutation F) r) (L.disjoint D f s hs)
    (L.compatible D f r hr s hs)
  have hi (i j) := (ht i j).trans (hs i j)
  refine ⟨t,L.agree ?_ ?_,hi,hk⟩
  · intro i j
    rw [MonoidHom.comp_apply,hi,item_label]
  · intro k
    rw [MonoidHom.comp_apply,hk]
    exact DFunLike.congr_fun ((D.combine_down (L.permutation F) r).trans hr) k

end GI.Auxiliary.SingleExponential.Central.Layer

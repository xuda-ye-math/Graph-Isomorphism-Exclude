module

public import GIReduce.Vector.Homogeneous.Quartic.System.Centralizer
public import GITheory.Group.Services.Search.Quotient
public import GITheory.Vector.Homogeneous.Quartic.Cyclic.Socle

@[expose] public section

/-!
# Computing the socle of a radical-free permutation quotient

At each nontrivial stage an atom gives a perfect minimal normal subgroup.
Intersecting the remaining subgroup with its centralizer removes this
minimum and retains every other minimum. At most the square of the
permutation degree many proper descents occur. The generators of the
answer need only map onto the socle.
-/

namespace GI.Vector.Homogeneous.Split.Atoms

open GI.Service GI.RadicalFree GI.Quartic Subgroup

variable {G H X : Type} [Group G] [Group H] [Fintype X] [DecidableEq X] [DecidableEq H]
    {d : ℕ} (D : Domain H X) (π : H →* G) (hπ : Function.Surjective π)
    (s : List H) (hs : listGroup s = ⊤) (t : List H) (ht : listGroup t = π.ker)
    (hr : RadicalFree G) (hg : GammaHat d G)

def chooseAtom (l : List H) (hn : (listGroup l).Normal) (hk : π.ker ≤ listGroup l)
    (q : H) (hq : q ∈ listGroup l) (hne : q ∉ listGroup t) :
    {a : listGroup l // SimpleAt (π a.val)} := by
  let K := listGroup l
  let p := π.subgroupMap K
  have hm : π q ∈ K.map π := mem_map_of_mem π hq
  have : Nontrivial (K.map π) := ⟨⟨⟨π q,hm⟩,1,fun he =>
    hne (ht.ge (MonoidHom.mem_ker.mpr (congrArg Subtype.val he)))⟩⟩
  have hle : listGroup t ≤ K := ht.le.trans hk
  have hker : listGroup (liftList K t hle) = p.ker := by
    rw [liftList_eq,ht]
    ext x
    exact MonoidHom.mem_ker.trans
      ((show π x.val = 1 ↔ p x = 1 from ⟨fun h => Subtype.ext h,
        fun h => congrArg Subtype.val h⟩).trans MonoidHom.mem_ker.symm)
  let a := (D.restrict K).atom (fullList K l rfl) (fullList_eq _ _ _) p
    (π.subgroupMap_surjective K) (liftList K t hle) hker
  exact ⟨a.val,a.property.up (hn.map π hπ).isSubnormal⟩

omit [Fintype X] [DecidableEq X] [DecidableEq H] in
theorem cuts {a : G} (ha : SimpleAt a) (hp : Group.IsPerfect (hull a)) :
    a ∉ centralizer (hull a : Set G) := by
  have : Nontrivial (hull a) := ⟨⟨element a,1,fun he => ha.1 (congrArg Subtype.val he)⟩⟩
  intro hc
  have := le_centralizer_iff_isMulCommutative.mp (spans a _ inferInstance hc)
  exact Group.IsPerfect.not_isSolvable (hull a) inferInstance

include hπ hs in
theorem add_atom (a : H) (v : List H) :
    (listGroup (D.reduce (D.normal s [a] ++ v))).map π =
      hull (π a) ⊔ (listGroup v).map π := by
  rw [D.reduce_eq,listGroup_append,D.normal_eq hs,Subgroup.map_sup,map_normalClosure _ _ hπ]
  simp [hull]

structure Result (π : H →* G) (l : List H) (m : ℕ) where
  gens : List H
  short : gens.length ≤ m^2
  inside : (listGroup gens).map π ≤ socle G
  covers : ∀ M : minima G, M.val ≤ (listGroup l).map π → M.val ≤ (listGroup gens).map π

def collect : (n : ℕ) → (l : List H) → (listGroup l).Normal → π.ker ≤ listGroup l →
    Nat.card (listGroup l) < 2^n → Result π l (Fintype.card X)
  | 0,l,_,_,h => by
    have : Finite H := Finite.of_injective _ D.faithful
    exact False.elim ((not_lt_of_ge (Nat.card_pos (α := listGroup l))) h)
  | n+1,l,hn,hk,h => by
    have : Finite H := Finite.of_injective _ D.faithful
    have : Finite G := hg.1
    match he : D.outside l t with
    | none =>
      have hb : (listGroup l).map π = ⊥ :=
        (Subgroup.map_eq_bot_iff _).mpr ((D.outside_none _ _ he).trans ht.le)
      refine ⟨[],Nat.zero_le _,by simp [listGroup],?_⟩
      intro M hm
      exact (hm.trans hb.le).trans bot_le
    | some q =>
      have hq := D.outside_some _ _ he
      let a := chooseAtom D π hπ t ht l hn hk q hq.1 hq.2
      let x := a.val.val
      have hx : SimpleAt (π x) := a.property
      obtain ⟨hp,hm⟩ := minimal_of_atom hr hx
      let M := hull (π x)
      let l' := centralize D π hπ s hs t ht x hx hp (hg.subgroup M) l
      have heq : listGroup l' = listGroup l ⊓ (centralizer (M : Set G)).comap π :=
        centralize_eq _ _ _ _ _ _ _ _ _ _ _ _
      have hn' : (listGroup l').Normal := by rw [heq]; infer_instance
      have hk' : π.ker ≤ listGroup l' := by rw [heq]; exact le_inf hk (π.ker_le_comap _)
      have hd : listGroup l' < listGroup l := by
        rw [heq]
        exact lt_of_le_not_ge inf_le_left fun he => cuts hx hp (he a.val.property).2
      have hc : Nat.card (listGroup l') < 2^n := by
        rw [pow_succ'] at h
        exact (Nat.lt_of_mul_lt_mul_left ((subgroup_doubles hd).trans_lt h))
      let r := collect n l' hn' hk' hc
      refine ⟨_,D.reduce_bound (D.normal s [x] ++ r.gens),?_,?_⟩
      · rw [add_atom D π hπ s hs]
        exact sup_le (le_iSup (fun K : minima G => K.val) ⟨M,inferInstance,hm⟩) r.inside
      intro N hN
      rw [add_atom D π hπ s hs]
      by_cases he : N.val = M
      · exact he.le.trans le_sup_left
      have hcentral := (minimal N).distinct_centralize hm he
      apply le_trans _ le_sup_right
      apply r.covers
      intro y hy
      obtain ⟨z,hz,rfl⟩ := hN hy
      exact ⟨z,heq.ge ⟨hz,hcentral hy⟩,rfl⟩

def finished : Result π s (Fintype.card X) :=
  let _ : (listGroup s).Normal := by rw [hs]; infer_instance
  have hk : π.ker ≤ listGroup s := le_top.trans hs.ge
  have h : Nat.card (listGroup s) < 2^(Fintype.card X^2 + 1) := by
    rw [hs,card_top]
    have hle := card_le_degree_pow D.ρ D.faithful
    rw [Nat.card_eq_fintype_card (α := X),← Nat.pow_two] at hle
    exact hle.trans_lt (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _))
  collect D π hπ s hs t ht hr hg _ s inferInstance hk h

def socleRows : List H := (finished D π hπ s hs t ht hr hg).gens

theorem socleRows_eq : (listGroup (socleRows D π hπ s hs t ht hr hg)).map π = socle G := by
  let r := finished D π hπ s hs t ht hr hg
  apply le_antisymm r.inside
  apply iSup_le
  intro M
  apply r.covers
  rw [hs,map_top_of_surjective _ hπ]
  exact le_top

theorem socleRows_bound : (socleRows D π hπ s hs t ht hr hg).length ≤ (Fintype.card X)^2 := by
  exact (finished D π hπ s hs t ht hr hg).short

end GI.Vector.Homogeneous.Split.Atoms

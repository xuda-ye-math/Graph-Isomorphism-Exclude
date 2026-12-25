module

public import GIReduce.Bound.Height.AlignedTables.Transport

@[expose] public section

/-!
# Kernel of a stabilizer-class action

A removed element fixing the computed labels is trivial, by
visibility. The same action on the full row therefore has kernel
equal to the centralizer of the removed subgroup.
-/

namespace GI.Faithful.Linked.Presented.Cuts

open GI.Height GI.Height.Alignment Subgroup
open scoped commutatorElement

variable {G Q : Type} [Group G] [Group Q] [Finite G] [DecidableEq G] {d m s k n : ℕ}
    {x : Presented d m s k n G Q} (T : x.Cuts)

noncomputable def screen (i : Fin k) : x.Source i →* Perm n :=
  T.action.comp (Copies.embed x.P i)

theorem screen_name (i : Fin k) (w : x.Source i) (p : Fin n) :
    T.screen i w (T.names.name p) = T.names.name (x.realize i w p) := by
  obtain ⟨y,hy,_⟩ := Copies.single x.P i w
  rw [← hy,screen,MonoidHom.comp_apply,T.action_name,Copies.embed_rows,x.realize_rows]

theorem screen_one (i : Fin k) (w : x.Source i) :
    T.screen i w = 1 ↔ ∀ p, x.P.owner p = i →
      T.names.name (x.realize i w p) = T.names.name p := by
  constructor
  · intro h p _
    rw [← T.screen_name,h,Equiv.Perm.one_apply]
  intro h
  apply Equiv.ext
  intro p
  by_cases hp : T.names.name p = p
  · rw [← hp,T.screen_name]
    by_cases hi : x.P.owner p = i
    · exact h p hi
    rw [x.realize_outside _ _ hi,Equiv.Perm.one_apply]
  exact T.invariant.action_unused _ p hp

theorem screen_trivial (hd : T.Detected) (i : Fin k) (w : T.removed i)
    (hw : T.screen i w.val = 1) : w = 1 := by
  by_contra hn
  obtain ⟨u,p,hu,hp⟩ := hd i w hn
  by_cases hi : x.P.owner p = i
  · have he := ((T.screen_one i w.val).mp hw p hi).symm
    exact hp (((T.names_iff i p _ hi ((x.realize_owner i w.val p).trans hi)).mp he
      u.val u.property).mp hu)
  exact hp (by rw [x.realize_outside _ _ hi,hu])

theorem screen_kernel (hd : T.Detected) (i : Fin k) (w : x.Source i) :
    T.screen i w = 1 ↔ w ∈ centralizer (T.removed i : Set (x.Source i)) := by
  constructor
  · intro hw
    apply mem_centralizer_iff.mpr
    intro z hz
    set v := ⁅z,w⁆
    have hv : v ∈ T.removed i := commutator_le_left _ ⊤
      (commutator_mem_commutator hz (mem_top w))
    have he : T.screen i v = 1 := by
      rw [show v = ⁅z,w⁆ by rfl,map_commutatorElement,hw,commutatorElement_one_right]
    exact commutatorElement_eq_one_iff_mul_comm.mp
      (congrArg Subtype.val (T.screen_trivial hd i ⟨v,hv⟩ he))
  intro hw
  apply (T.screen_one _ _).mpr
  intro p hp
  apply (T.names_iff i _ _ ((x.realize_owner _ _ _).trans hp) hp).mpr
  intro z hz
  have he := congrArg (x.realize i) (mem_centralizer_iff.mp hw z hz)
  rw [map_mul,map_mul] at he
  rw [← Equiv.Perm.mul_apply,he,Equiv.Perm.mul_apply,(x.realize i w).injective.eq_iff]

theorem row_iff (hd : T.Detected) (i : Fin k) (y : x.P.read.ker) :
    (∀ p, x.P.owner p = i → T.action y.val (T.names.name p) = T.names.name p) ↔
      Copies.rows x.P y i ∈ centralizer (T.removed i : Set (x.Source i)) := by
  rw [← T.screen_kernel hd,T.screen_one,x.realize_rows]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [T.action_name,x.P.patch_inside i y hp]

theorem top_iff (hd : T.Detected) (y : x.P.read.ker) :
    T.action y.val = 1 ↔
      ∀ i, Copies.rows x.P y i ∈ centralizer (T.removed i : Set (x.Source i)) := by
  constructor
  · intro he i
    apply (T.row_iff hd i y).mp
    intro p _
    rw [he,Equiv.Perm.one_apply]
  intro h
  apply Equiv.ext
  intro p
  by_cases hp : T.names.name p = p
  · rw [← hp]
    exact (T.row_iff hd _ y).mpr (h (x.P.owner p)) p rfl
  exact T.invariant.action_unused _ p hp

noncomputable def original := T.action.comp x.P.lift

theorem agree_iff (hd : T.Detected) (g b : G) :
    T.Agree g b ↔ x.P.top g = x.P.top b ∧ T.original g = T.original b := by
  constructor
  · rintro ⟨y,he,hy⟩
    have ht := MonoidHom.mem_ker.mp y.property
    have hu : T.original y.val = 1 := by
      apply (T.top_iff hd (x.P.prior y)).mpr
      intro i
      rw [Copies.prior]
      exact hy i
    rw [he,map_mul,map_inv,mul_inv_eq_one] at ht hu
    exact ⟨ht,hu⟩
  rintro ⟨ht,hu⟩
  let y : x.P.top.ker := ⟨g*b⁻¹,by rw [MonoidHom.mem_ker,map_mul,map_inv,ht,mul_inv_cancel]⟩
  have he : T.original (g*b⁻¹) = 1 := by rw [map_mul,map_inv,hu,mul_inv_cancel]
  refine ⟨y,rfl,fun i => ?_⟩
  have hi := (T.top_iff hd (x.P.prior y)).mp he i
  rwa [Copies.prior] at hi

end GI.Faithful.Linked.Presented.Cuts

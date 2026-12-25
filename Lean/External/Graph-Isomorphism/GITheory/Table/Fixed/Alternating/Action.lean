module

public import GITheory.Table.Fixed.Alternating.Profiles

@[expose] public section

/-!
# Natural permutation action of the abstract group

Conjugation transports the reconstructed sets of triples. Looking up
the resulting set determines the image of a numbered point. Relative
to any witness model this action is precisely a relabeling of the
natural action, so its image is the whole alternating group.
-/

namespace GI.Tables.Fixed.Recognition.Sample

open Equiv GI.Tables.Label.Decode

variable {T : Type} [Group T] [DecidableEq T] {d v : ℕ} (z : Sample T d)

abbrev Index := Fin z.points.length

def number (p : Finset T) (hp : p ∈ z.points) : z.Index :=
  ⟨_,List.idxOf_lt_length_of_mem hp⟩

theorem at_number (p : Finset T) (hp : p ∈ z.points) : z.points.get (z.number p hp) = p :=
  List.idxOf_get _

def rename (g : T) (p : Finset T) := p.map (MulAut.conj g).toEquiv.toEmbedding

namespace Model

variable {z} {f : T ≃* Alt v} (u : z.Model f)
include u

theorem transported (x : Fin v) (g : T) :
    rename g (z.profile f x) = z.profile f (image f g x) := by
  ext t
  rw [rename,Finset.mem_map_equiv,profile,profile,Finset.mem_filter,Finset.mem_filter,
    List.mem_toFinset,List.mem_toFinset,u.member,u.member]
  change (image f ((conjugate T).act t g)).IsThreeCycle ∧
    x ∈ (image f (g⁻¹ * t * g)).support ↔ _
  apply and_congr
  · exact ⟨fun ht => by simpa using triple_conj f ht g⁻¹,fun ht => triple_conj f ht g⟩
  rw [Perm.mem_support,Perm.mem_support]
  unfold image
  rw [map_mul,map_mul,map_inv]
  exact not_congr (GI.Alternating.fixed_conjugate _ _ _)

def index (x : Fin v) : z.Index :=
  z.number (z.profile f x) ((u.represented _).mpr ⟨x,rfl⟩)

theorem profile_at (x : Fin v) : z.points.get (u.index x) = z.profile f x := z.at_number _ _

theorem bijective : Function.Bijective u.index := by
  constructor
  · intro x y he
    exact u.distinguish ((u.profile_at x).symm.trans
      ((congrArg z.points.get he).trans (u.profile_at y)))
  · intro i
    obtain ⟨x,hx⟩ := (u.represented _).mp (z.points.get_mem i)
    exact ⟨x,z.nodup.injective_get ((u.profile_at x).trans hx)⟩

noncomputable def numbering : Fin v ≃ z.Index := Equiv.ofBijective _ u.bijective

theorem degree : z.points.length = v := by
  simpa only [Index,Nat.card_fin] using Nat.card_congr u.numbering.symm

end Model

theorem closed (g : T) (i : z.Index) : rename g (z.points.get i) ∈ z.points := by
  obtain ⟨v,f,u⟩ := z.model
  obtain ⟨x,hx⟩ := (u.represented _).mp (z.points.get_mem i)
  rw [← hx,u.transported]
  exact (u.represented _).mpr ⟨_,rfl⟩

def move (g : T) (i : z.Index) : z.Index := z.number _ (z.closed g i)

theorem moved : ∃ e : T ≃* Alt z.points.length, ∀ g i, z.move g i = (e g).val i := by
  obtain ⟨v,f,u⟩ := z.model
  refine ⟨f.trans u.numbering.altCongrHom,?_⟩
  intro g i
  obtain ⟨x,rfl⟩ := u.numbering.surjective i
  rw [MulEquiv.trans_apply,Equiv.altCongrHom_apply_coe,Equiv.permCongr_apply,
    Equiv.symm_apply_apply]
  apply z.nodup.injective_get
  rw [move,z.at_number]
  change rename g (z.points.get (u.index x)) = z.points.get (u.index (image f g x))
  rw [u.profile_at,u.profile_at,u.transported]

theorem size : 9 ≤ z.points.length ∧ z.points.length ≤ d := by
  obtain ⟨v,f,u⟩ := z.model
  rw [u.degree]
  exact ⟨u.large,u.bound⟩

def perm (g : T) : Perm z.Index where
  toFun := z.move g
  invFun := z.move g⁻¹
  left_inv i := by
    obtain ⟨e,he⟩ := z.moved
    rw [he,he,map_inv,Subgroup.coe_inv]
    exact (e g).val.symm_apply_apply i
  right_inv i := by
    obtain ⟨e,he⟩ := z.moved
    rw [he,he,map_inv,Subgroup.coe_inv]
    exact (e g).val.apply_symm_apply i

theorem implemented : ∃ e : T ≃* Alt z.points.length, ∀ g, z.perm g = (e g).val := by
  obtain ⟨e,he⟩ := z.moved
  exact ⟨e,fun g => Perm.ext (he g)⟩

def hom : T →* Alt z.points.length where
  toFun g := ⟨z.perm g,by
    obtain ⟨e,he⟩ := z.implemented
    rw [he]
    exact (e g).property⟩
  map_one' := by
    obtain ⟨e,he⟩ := z.implemented
    exact Subtype.ext ((he 1).trans (congrArg Subtype.val (map_one e)))
  map_mul' g h := by
    obtain ⟨e,he⟩ := z.implemented
    apply Subtype.ext
    change z.perm (g * h) = z.perm g * z.perm h
    rw [he,he,he,map_mul]
    rfl

theorem hom_bijective : Function.Bijective z.hom := by
  obtain ⟨e,he⟩ := z.implemented
  have hh : z.hom = e.toMonoidHom := MonoidHom.ext fun g => Subtype.ext (he g)
  rw [hh]
  exact e.bijective

end GI.Tables.Fixed.Recognition.Sample

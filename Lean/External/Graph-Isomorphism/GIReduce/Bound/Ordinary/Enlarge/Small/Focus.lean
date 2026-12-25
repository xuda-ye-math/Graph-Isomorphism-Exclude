module

public import GIReduce.Bound.Ordinary.Enlarge.Small.Select

@[expose] public section

/-!
# Compact top and entry actions for one independent problem

The cover acts on the root and one sampled row. This can be a
larger image than its action on the requested part. Inclusion of
kernels suffices for matching. Both actions belong to the bounded
composition class because the enlarged pair group does.
-/

namespace GI.Faithful.Linked.Input

variable {G Q : Type} [Group G] [Group Q] {d m s k n a : ℕ} (t : Input d m s k n G Q)

open GI.Faithful.Ordinary.Table.Local

structure Focus (a : ℕ) where
  split : Split t.numbered
  zero : Nat.clog 2 (Nat.card split.top.range) = 0
  small : split.t ≤ 4*a
  classBound : GammaHat d G
  degree : Fin k → ℕ
  row : ∀ i, degree i ≤ 4*a
  size : ∀ i, degree i ≤ 4*n
  action : ∀ i, G →* Perm (degree i)
  fixes : ∀ i g, action i g = 1 → ∀ x ∈ t.S.fiber i, t.S.points.act x g = x

end GI.Faithful.Linked.Input

namespace GI.Faithful.Linked.Input.CompactRows

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Table.Local

variable {G Q : Type} [Group G] [Group Q] {d m s k n a l : ℕ} {t : Input d m s k n G Q}
    (C : t.CompactRows a)

variable (A : Parts t.S.rows (Fin l)) (i : Fin k) (u : ℕ) (z : GeneratorCoset (t.S.isotropy i))
    (p : Fin l)

def paired :=
  (Presented.Side.productAction (C.action i) (C.action (sample A i u p))).comp
    ((t.S.inclusion i (t.groupAt i z)).prod (t.S.inclusion i (t.groupAt i z)))

theorem paired_ker (g : t.groupAt i z) :
    C.paired A i u z p g = 1 ↔
      C.action i g.val.val = 1 ∧ C.action (sample A i u p) g.val.val = 1 := by
  let f := (C.action i).prod (C.action (sample A i u p))
  let e := finSumFinEquiv.permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sumCongrHom (Fin (C.degree i)) (Fin (C.degree (sample A i u p))))
  have he : Function.Injective e :=
    finSumFinEquiv.permCongrHom.injective.comp Equiv.Perm.sumCongrHom_injective
  change e (f g.val.val) = 1 ↔ _
  rw [← map_one e,he.eq_iff]
  exact Prod.ext_iff

def focus (b : Fin n → Bool) (hp : GammaHat d t.S.points.toPerm.range)
    (L : Linkage (S := t.S) A t.source) (hz : t.screen A i u z = true) :
    (t.stageProblem A i u b z hp).Focus a where
  split := C.tagSplit i z hp
  zero := C.tag_log i z hp
  small := (C.tag_degree i z hp).trans (Nat.mul_le_mul_right _ (by decide))
  classBound := (C.classBound.subgroup _).subgroup _
  degree p := C.degree i + C.degree (sample A i u p)
  row p := by have := C.small i; have := C.small (sample A i u p); omega
  size p := by have := C.size i; have := C.size (sample A i u p); omega
  action p := C.paired A i u z p
  fixes p g h := C.two_rows A i u z p L hz g ((C.paired_ker A i u z p g).mp h).1
    ((C.paired_ker A i u z p g).mp h).2

end GI.Faithful.Linked.Input.CompactRows

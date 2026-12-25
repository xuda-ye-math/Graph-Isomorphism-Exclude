module

public import GITheory.Position.Wreath
public import GITheory.Position.PointInput

@[expose] public section

/-!
# Short tests in a product with position permutations

The group supplying the test may be a cover. Its invisible kernel
must vanish in the tested quotient. If the least normal lift moves a
slot, use the permutation test. Otherwise one local observation suffices.
-/

noncomputable section
namespace GI.Position

universe u v

variable {S : Type u} {X : Type v} [Group S]

namespace Slots

variable (D : Slots S X)

def lock (I : Finset X) := ⨅ x ∈ I, D.idle x

theorem mem_lock {I : Finset X} {g : S} :
    g ∈ D.lock I ↔ ∀ x ∈ I, g ∈ D.idle x := by simp [lock, Subgroup.mem_iInf]

theorem lock_anti {I J : Finset X} (h : I ⊆ J) : D.lock J ≤ D.lock I :=
  fun _ hg => D.mem_lock.mpr fun x hx => D.mem_lock.mp hg x (h hx)

theorem lock_union [DecidableEq X] (I J : Finset X) :
    D.lock (I ∪ J) = D.lock I ⊓ D.lock J := by
  ext g
  simp [mem_lock, Finset.mem_union, or_imp, forall_and]

end Slots

namespace WreathAction

variable {G : Type v} [Group G] {T : Type*} [Group T]
    (f : S →* Wreath G X)

theorem lock_iff {g : S} {I : Finset X} :
    g ∈ (slots f).lock I ↔ ∀ x ∈ I, (f g).outer x = x ∧ (f g).base x = 1 := by
  rw [Slots.mem_lock]
  exact forall_congr' fun _ => forall_congr' fun _ => idle_iff _

theorem slot_points [Finite S] [Finite X] [IsSimpleGroup T] [Group.IsPerfect T]
    (base : RightAction.ShortTest.DoubleCase.{v,_} T) (p : S →* T) (hp : Function.Surjective p)
    (hk : f.ker ≤ p.ker) :
    ∃ I : Finset X, I.Nonempty ∧ I.card ≤ 1 + Nat.log 2 (Nat.card X) ∧
      ∃ t, ∀ g ∈ (slots f).lock I, p g ≠ t := by
  classical
  obtain ⟨L⟩ := exists_lift hp
  let q := (Wreath.projection G X).comp f
  by_cases h : ∃ g : L.J, q g.val ≠ 1
  · have ht : L.J ≤ ⊤ := le_top
    have he : q.ker ≤ p.ker := by
      have hm := L.local_kernel ht (q.comp (⊤ : Subgroup S).subtype) h
      exact fun g hg => hm (show (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup S)) ∈
        (q.comp (⊤ : Subgroup S).subtype).ker from hg)
    let ρ := RightAction.ofPerm q
    have hq : ρ.toPerm.ker ≤ p.ker := by rw [RightAction.toPerm_ofPerm]; exact he
    obtain ⟨I,hi,hc,t,ht'⟩ := RightAction.ShortTest.reduce_to_double base ρ p hp hq
    refine ⟨I,hi,hc,t,fun g hg => ht' g ?_⟩
    intro x hx
    exact Equiv.Perm.inv_eq_iff_eq.mpr ((lock_iff f).mp hg x hx).1.symm
  · push Not at h
    have fixed_all (x : X) : L.J ≤ fixed f x := by
      intro g hg
      change q g x = x
      rw [show q g = 1 from h ⟨g,hg⟩]
      rfl
    have he : ∃ (x : X) (g : L.J), (f g.val).base x ≠ 1 := by
      by_contra! ht
      have hs : L.J ≤ p.ker := by
        intro g hg
        apply hk
        exact MonoidHom.mem_ker.mpr (Wreath.ext (funext fun x => ht x ⟨g,hg⟩) (h ⟨g,hg⟩))
      exact top_ne_bot (L.onto.symm.trans ((Subgroup.map_eq_bot_iff _).mpr hs))
    obtain ⟨x,g,hg⟩ := he
    have hm := L.local_kernel (fixed_all x) (localMap f x) ⟨g,hg⟩
    obtain ⟨t,ht⟩ := exists_ne (1 : T)
    refine ⟨{x},Finset.singleton_nonempty x,by simp,t,?_⟩
    intro y hy
    obtain ⟨hx,hel⟩ := (lock_iff f).mp hy x (Finset.mem_singleton_self x)
    have hz : p y = 1 := MonoidHom.mem_ker.mp (hm
      (show (⟨y,hx⟩ : fixed f x) ∈ (localMap f x).ker from MonoidHom.mem_ker.mpr hel))
    exact fun hyt => ht (hyt.symm.trans hz)

end WreathAction
end GI.Position

module

public import GITheory.Position.Orbits
public import GITheory.Group.Splitting.Test

@[expose] public section

/-!
# Separate position tests and local tests

An outer test watches a position but leaves its local action unrestricted.
A local test fixes one position and its local action. In the detection
argument only one kind is needed at a time.
-/

noncomputable section
namespace GI.Position.BudgetTest

open WreathAction

universe u v
variable {S : Type u} {A X : Type v} [Group S] [Group A] (f : S →* Wreath A X)

def watch (J : Finset X) : Subgroup S := ⨅ x ∈ J, fixed f x

theorem mem_watch {J : Finset X} {g : S} :
    g ∈ watch f J ↔ ∀ x ∈ J, (f g).outer x = x := by
  simp only [watch,Subgroup.mem_iInf]
  rfl

def dual (U J : Finset X) : Subgroup S := (slots f).lock U ⊓ watch f J

theorem mem_dual {U J : Finset X} {g : S} :
    g ∈ dual f U J ↔ (∀ x ∈ U, (f g).outer x = x ∧ (f g).base x = 1) ∧
      ∀ x ∈ J, (f g).outer x = x := by
  simp only [dual,Subgroup.mem_inf,lock_iff,mem_watch]

def test (I U J : Finset X) : Subgroup S := (slots f).lock I ⊓ dual f U J

@[simp] theorem test_empty (I : Finset X) : test f I ∅ ∅ = (slots f).lock I := by
  ext
  simp [test,mem_dual]

theorem slot_points {T : Type*} [Group T] [Finite S] [Finite X] [IsSimpleGroup T]
    [Group.IsPerfect T] (p : S →* T) (hp : Function.Surjective p)
    (hk : f.ker ≤ p.ker) :
    ∃ U J : Finset X, U.card ≤ 1 ∧ J.card ≤ Splitting.budget (Nat.card X) ∧
      ∃ t, ∀ g ∈ dual f U J, p g ≠ t := by
  classical
  obtain ⟨L⟩ := exists_lift hp
  let q := (Wreath.projection A X).comp f
  by_cases h : ∃ g : L.J, q g.val ≠ 1
  · have ht : L.J ≤ ⊤ := le_top
    have he : q.ker ≤ p.ker := by
      have hm := L.local_kernel ht (q.comp (⊤ : Subgroup S).subtype) h
      exact fun g hg => hm (show (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup S)) ∈
        (q.comp (⊤ : Subgroup S).subtype).ker from hg)
    let ρ := RightAction.ofPerm q
    have hq : ρ.toPerm.ker ≤ p.ker := by rw [RightAction.toPerm_ofPerm]; exact he
    obtain ⟨I,_,hc,t,ht'⟩ := Splitting.point_test ρ p hp hq
    refine ⟨∅,I,by simp,hc,t,fun g hg => ht' g ?_⟩
    intro x hx
    exact Equiv.Perm.inv_eq_iff_eq.mpr ((mem_watch f).mp hg.2 x hx).symm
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
    refine ⟨{x},∅,by simp,by simp,t,?_⟩
    intro y hy
    obtain ⟨hx,hel⟩ := (lock_iff f).mp hy.1 x (Finset.mem_singleton_self x)
    have hz : p y = 1 := MonoidHom.mem_ker.mp (hm
      (show (⟨y,hx⟩ : fixed f x) ∈ (localMap f x).ker from MonoidHom.mem_ker.mpr hel))
    exact fun hyt => ht (hyt.symm.trans hz)

end GI.Position.BudgetTest

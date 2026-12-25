module

public import GIE.Integration.Restriction
public import GIE.Closure.Compute

@[expose] public section

/-! # Specializing the scene format to the two graph closures -/

noncomputable section
namespace GIE

open GI GI.FiniteAlgebra.Transport GIE.Closure GIE.Arrays GIE.Lift GIE.Boundary

namespace Lift.Scene

variable {n : ℕ} (G H : SimpleGraph (Fin n)) (X Y : Fin n → Fin n → Bits)
  (U V : Mark n) (t : ℕ)

def plain : Scene n := ⟨fun _ => [],U,fun i j => binary (G.Adj i j)⟩

def coloured : Scene n := ⟨fun i => X i i,U,fun i j => colors (tag G X i j)⟩

theorem plain_domain : (plain G U).domain t = ordinary G t U :=
  (recode _ _ _ _ (u := fun _ => []) (fun _ _ _ => Subsingleton.elim ..)
    binary_injective).symm

theorem coloured_domain : (coloured G X U).domain t = paired G X t U :=
  (recode _ _ _ _ (u := id) Function.injective_id colors_injective).symm

theorem plain_matches (f : Maps n) :
    (plain G U).Matches (plain H V) f ↔
      (∀ x, V x ↔ U (f x)) ∧ (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) :=
  ⟨fun h => ⟨h.seed,fun x y => Iff.of_eq (binary_injective (h.arc x y))⟩,
   fun h => ⟨fun _ => rfl,h.1,fun x y => congrArg binary (propext (h.2 x y))⟩⟩

theorem coloured_matches (f : Maps n) :
    (coloured G X U).Matches (coloured H Y V) f ↔
      (∀ x, V x ↔ U (f x)) ∧ (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧
      (∀ x y, Y x y = X (f x) (f y)) := by
  constructor
  · intro h
    have e (x y) : tag H Y x y = tag G X (f x) (f y) := colors_injective (h.arc x y)
    exact ⟨h.seed,fun x y => Iff.of_eq (congrArg (fun z => z.2.1) (e x y)),
      fun x y => congrArg (fun z => z.2.2.1) (e x y)⟩
  · rintro ⟨s,a,c⟩
    refine ⟨fun x => c x x,s,fun x y => congrArg colors ?_⟩
    simp only [tag,f.injective.eq_iff,a,c]

end Lift.Scene

namespace Lift.Family

variable {n t : ℕ} {A B : Scene n} (F : Lift.Family A B t)

/-- The answer predicate has no reference to maps on the complements. -/
def Answer (r : Candidate.Result (amount (A.domain t))) : Prop :=
  Short r ∧
  (∀ c, r = some c → GammaHat t (listGroup c.generators)) ∧
  (∀ v ∈ answers r, ∃ q : Maps n, Shows (A.domain t) (B.domain t) q v ∧
    (∀ i, B.seed i ↔ A.seed (q i)) ∧ F.accepts q) ∧
  (∀ f, A.Matches B f → F.accepts f →
    ∃ v ∈ answers r, Shows (A.domain t) (B.domain t) f v) ∧
  (((∀ x, A.domain t x) ∨ (∀ x, B.domain t x)) → ∀ v,
    v ∈ answers r ↔ ∃ f, A.Matches B f ∧ F.accepts f ∧ Shows (A.domain t) (B.domain t) f v)

theorem interpret (w : F.Table) (ht : 5 ≤ t) (r : Candidate.Result (amount (A.domain t)))
    (h : (F.request w ht).Contract r) (full : (F.request w ht).ExactOnFull r) : F.Answer r := by
  obtain ⟨s,k,c,d⟩ := h
  refine ⟨s,k,?_,fun f u v => d f ⟨u,(F.allowed_iff w ht f).mpr v⟩,?_⟩
  · intro v hv
    obtain ⟨q,m,x,y⟩ := c v hv
    exact ⟨q,m,x,(F.allowed_iff w ht q).mp y⟩
  · intro a v
    refine Iff.trans (full a v) ?_
    exact ⟨fun ⟨f,⟨x,y⟩,z⟩ => ⟨f,x,(F.allowed_iff w ht f).mp y,z⟩,
      fun ⟨f,x,y,z⟩ => ⟨f,⟨x,(F.allowed_iff w ht f).mpr y⟩,z⟩⟩

end Lift.Family

/-- The promise is expressed on the actual seeds, with no restriction on
the choice of the stored bijection between their complements. -/
theorem RestrictionBound.family {p : RAM.Program} {a b n t : ℕ}
    (h : RestrictionBound p a b) {A B : Scene n} (F : Lift.Family A B t)
    (w : F.Table) (ht : 5 ≤ t) :
    let u := F.request w ht
    ∃ r : Candidate.Result (amount (A.domain t)),
      F.Answer r ∧ RAM.RunsIn p (Restriction.input u) (u.reply r)
        (LogSquaredBudget a b (Restriction.input u).length t) := by
  obtain ⟨r,c,full,e⟩ := h.1 (F.request w ht)
  exact ⟨r,F.interpret w ht r c full,e⟩

end GIE

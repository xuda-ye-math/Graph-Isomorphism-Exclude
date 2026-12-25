module

public import GITheory.LogSquared.Positions.MoveGapPull

@[expose] public section

/-!
# Counting all disjoint five-letter subgroups at the same time
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
namespace Five
open GI.Abelian.Letters
abbrev Alt := alternatingGroup (Fin 5)

theorem simple : IsSimpleGroup Alt := alternatingGroup.isSimpleGroup (by rw [Nat.card_fin])
theorem perfect : Group.IsPerfect Alt := Alternating.perfect (by rw [Nat.card_fin])

variable {a : ℕ}

def letters (i : Fin (a/5)) : Fin 5 ↪ Fin a where
  toFun x := ⟨5*i.val+x.val,by omega⟩
  inj' := by intro x y h; have := congrArg Fin.val h; exact Fin.ext (by dsimp at this; omega)

theorem apart {i j : Fin (a/5)} (h : i ≠ j) (x y : Fin 5) :
    letters i x ≠ letters j y := by
  intro he
  apply h
  have := congrArg Fin.val he
  change 5*i.val+x.val = 5*j.val+y.val at this
  exact Fin.ext (by omega)

def system (a : ℕ) : Blocks (alternatingGroup (Fin a))
    (fun _ : Fin (a/5) => Alt) (fun _ => Alt) where
  put i := embed (letters i)
  faithful i := embed_injective _
  commute := fun _ _ h => embed_disjoint _ _ (apart h)
  read _ := MonoidHom.id Alt
  onto _ := surjective_id
  central _ := by
    have := simple
    have := perfect
    exact Family.center_id

theorem faithful (a : ℕ) : Injective (system a).product := by
  apply (MonoidHom.ker_eq_bot_iff _).mp
  apply bot_unique
  intro x hx
  apply mem_bot.mpr
  funext i
  have := simple
  have := perfect
  have h : x i ∈ center Alt := (system a).kernel_central x hx i
  rw [Simple.center_bot] at h
  exact h

variable {J : Type} (m : J → ℕ)

def joint : ((Σ j, Fin (m j/5)) → Alt) →* (∀ j, alternatingGroup (Fin (m j))) :=
  MonoidHom.pi fun j => (system (m j)).product.comp
    (MonoidHom.pi fun i => Pi.evalMonoidHom (fun _ => Alt) (Sigma.mk j i))

theorem joint_inj : Injective (joint m) := by
  intro x y h
  funext ⟨j,i⟩
  have he : (system (m j)).product (fun l => x ⟨j,l⟩) =
      (system (m j)).product (fun l => y ⟨j,l⟩) := congrFun h j
  exact congrFun (faithful (m j) he) i

end Five
end Movement

namespace Named
open Movement
variable {G Q I J : Type} [Group G] [Finite G] [Group Q] [Fintype I] [Fintype J]
    (A : Named G I) [∀ i, Finite (A.E i)]

theorem gap_letters (main : CFSG) {q : G →* Q} (hq : Surjective q)
    {k : ℕ} (h : A.Gap q k) (m : J → ℕ)
    (v : (∀ j, alternatingGroup (Fin (m j))) →* Q) (hv : Injective v) :
    k * ∑ j, m j/5 ≤ countRate * A.linearCost := by
  have := Five.simple
  have := Five.perfect
  have he := (A.gap_subproduct (T := fun _ : Σ j, Fin (m j/5) => Five.Alt)
    main hq h (v.comp (Five.joint m)) (hv.comp (Five.joint_inj m))).1
  simpa only [Fintype.card_sigma,Fintype.card_fin] using he

end Named

end GI.LogSquared.Positions
end


module

public import GITheory.Group.Maps.Compute
public import Mathlib.Algebra.Group.Subgroup.Finite

@[expose] public section

/-!
# Retaining selected coordinates on a permutation chart

Use a paired stabilizer chain on two copies of the same chart. Each
generator inserts an old kernel generator on one row in the second
copy, and does the same in the first copy only on selected rows.
-/

namespace GI.Abelian.Types.Masking

variable {H B I X : Type*} [Group H] [Group B]
    (u : RightAction B X) (xs : List X) (hu : Function.Injective u.toPerm)
    (hx : ∀ x, x ∈ xs) [Fintype X] [DecidableEq X]
    (place : (I → H) →* B) [DecidableEq I] (rows : List I) (s : List H)

theorem paired (pairs : List (B × B)) (x y : B)
    (h : (x,y) ∈ listGroup pairs) (hu : Function.Injective u.toPerm)
    (hx : ∀ x, x ∈ xs) :
    (Paired.lift u u xs xs pairs y,y) ∈ listGroup pairs := by
  let w := Sift.recover (Paired.action u u) (xs.map Sum.inr) (xs.map Sum.inl) pairs (1,y)
  have hb := Paired.base u u xs xs hx hx hu hu (listGroup pairs)
  have hw : w ∈ listGroup pairs := Sift.recover_mem _ _ _ hb _
  have he : ∀ t ∈ xs.map (Sum.inr (α := X)),
      (Paired.action u u).act t w = (Paired.action u u).act t (1,y) := by
    apply Sift.recover_agrees _ _ _ hb h
    rw [List.forall_mem_map]
    exact fun _ _ => rfl
  have h₂ : w.2 = y := u.eq_of_act_eq hu fun t =>
    Sum.inr.inj (he _ (List.mem_map_of_mem (hx t)))
  change (w.1,y) ∈ listGroup pairs
  rw [← h₂]
  exact hw

def mask (b : I → Bool) : (I → H) →* (I → H) where
  toFun f i := if b i then f i else 1
  map_one' := by ext; simp
  map_mul' f g := by ext i; cases he : b i <;> simp [he]

def units := rows.flatMap fun i => s.map (MonoidHom.mulSingle (fun _ => H) i)

theorem units_length : (units rows s).length = rows.length * s.length := by
  simp only [units,List.length_flatMap,List.length_map,List.map_const',
    List.sum_replicate,smul_eq_mul]

theorem units_generated (hr : ∀ i, i ∈ rows) (hs : listGroup s = ⊤) :
    listGroup (units rows s) = ⊤ := by
  let _ := Fintype.ofList rows hr
  apply top_unique
  intro f _
  apply Subgroup.pi_mem_of_mulSingle_mem
  intro i
  have h : listGroup s ≤ (listGroup (units rows s)).comap
      (MonoidHom.mulSingle (fun _ => H) i) := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    exact Subgroup.subset_closure (List.mem_flatMap.mpr
      ⟨i,hr i,List.mem_map.mpr ⟨x,hx,rfl⟩⟩)
  exact h (hs.ge (Subgroup.mem_top _))

def pairs (b : I → Bool) := (units rows s).map ((place.comp (mask b)).prod place)

theorem pairs_length (b : I → Bool) :
    (pairs place rows s b).length = rows.length * s.length := by
  rw [pairs,List.length_map,units_length]

def clip (b : I → Bool) (x : B) := Paired.lift u u xs xs (pairs place rows s b) x

include hu hx in
theorem clip_eq (hr : ∀ i, i ∈ rows) (hs : listGroup s = ⊤)
    (b : I → Bool) (x : B) (h : x ∈ place.range) :
    ∃ f, place f = x ∧ place (mask b f) = clip u xs place rows s b x := by
  have hp : listGroup (pairs place rows s b) = ((place.comp (mask b)).prod place).range := by
    rw [pairs,listGroup_map,units_generated rows s hr hs,Subgroup.map_top]
  obtain ⟨g,rfl⟩ := h
  have hm := paired u xs (pairs place rows s b) (place (mask b g)) (place g)
    (hp.ge ⟨g,rfl⟩) hu hx
  obtain ⟨f,hf⟩ := hp.le hm
  exact ⟨f,congrArg Prod.snd hf,congrArg Prod.fst hf⟩

end GI.Abelian.Types.Masking

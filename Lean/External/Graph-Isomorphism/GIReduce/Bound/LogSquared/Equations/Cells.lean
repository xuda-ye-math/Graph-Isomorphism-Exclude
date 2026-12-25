module

public import GIReduce.Bound.LogSquared.Equations.Point
public import GIReduce.Bound.LogSquared.Affine.Prepare
public import GIReduce.Bound.LogSquared.Affine.Displacement
public import GIReduce.Bound.Ordinary.Linked.Validate

@[expose] public section

/-!
# A simultaneous table for all displacement equations
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Equations
open GI.Bound GI.Faithful GI.Faithful.Ordinary GI.Tasks
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open Track
open scoped IsMulCommutative GI.Faithful.Layer.Slice
universe i
variable {d w u a b k m e work calls : ℕ} {j g : Internal d} {c : Rules}
    {R : Frame j} {F : Frame g} {hd : 5 ≤ d} {y : Track.Ticket R e}
    {X : Tariff.Auxiliary.{i}} (go : Respond R e X c w u (Sum.inl y))
    (q : Affine.Raw.Item F hd)

open GI.Tables
variable {p l s M : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job N}
    {seed : x.Seed} (D : Affine.Rows seed l) (T : Numbered d s N.G)
    (L : Fin l → Fin l → N.Raw)

def aligned (i j : Fin l) : Answer N.G := (L i j).bind (select D.action i j)

theorem aligned_exact (i j : Fin l) :
    entries (aligned D L) i j =
      entries L i j ∩ {g | D.action.act i g = j} := by
  unfold entries aligned
  cases L i j with
  | none => exact (Set.empty_inter _).symm
  | some a => exact select_exact _ _ _ a

def Accurate : Prop := ∀ i j, entries L i j =
    {g | N.action.act g (D.source i) = D.target j}

theorem compatible (h : Accurate D L) : Compatible D.action (entries (aligned D L)) where
  moves i j g hg := by
    rw [aligned_exact] at hg
    exact hg.2
  ternary := by
    intro i i' j j' g t v hg ht hv
    rw [aligned_exact,h i j] at hg
    rw [aligned_exact,h i' j] at ht
    rw [aligned_exact,h i' j'] at hv
    rw [aligned_exact,h i j']
    exact ⟨N.action.vectors.act_ternary hg.1 ht.1 hv.1,D.action.act_ternary hg.2 ht.2 hv.2⟩

theorem simultaneous (hs : N.action.Simple) (h : Accurate D L) :
    Matches D.action (entries (aligned D L)) = x.solutions := by
  ext g
  change (∀ i, g ∈ entries (aligned D L) i (D.action.act i g)) ↔ _
  rw [← D.all_iff hs]
  apply forall_congr'
  intro i
  rw [aligned_exact,h i _]
  exact and_iff_left rfl


end GI.LogSquared.Wide.Equations
end

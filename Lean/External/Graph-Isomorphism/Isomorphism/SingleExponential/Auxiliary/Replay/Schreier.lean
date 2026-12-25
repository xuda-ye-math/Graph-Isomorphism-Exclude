module

public import Isomorphism.SingleExponential.Auxiliary.Replay.Visible
public import GIMachine.Quartic.Solvable.Selection.Cosets

@[expose] public section

/-!
# Bounded normalization search in the original letter order

Membership of the right ratio determines coset equality. The displayed
degree gives the cap for the existing bounded orbit algorithm. The ordered
Schreier residuals are sifted in the original numbered action.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Adaptive

open Formula First First.Image First.Quartic.Inflation First.Affine.Chart
open GI.Auxiliary.SingleExponential.Recursion GI.Position.Batches

universe u v

variable {C c : ℕ} {B : History C} {P : Type u} {read : P → Instance}
    {D : Contract.{u,v} B read c} {E : Encoding D}
    {α : Type} {Γ : Context α} {x : α → Node B read}

abbrev localAction (x : Node B read) := (action (read x.p)).comp x.frame.K.subtype

def SplitMembership (Γ : Context α) (x : α → Node B read)
    (b : ∀ i, Split (x i).frame) : Prop :=
  ∀ {β : Type} {Δ : Context β} (e : β → α) (k : Γ.Key → Δ.Key),
    (∀ a i, Δ.val (k a) i = Γ.val a (e i)) →
    ∀ g : ∀ i, (x (e i)).frame.K,
      Scan.Table Δ (fun i => action (read (x (e i)).p) (g i).val) →
      Num Δ (fun i => bit ((g i).val ∈ (b (e i)).L))

namespace Visible

variable (v : Visible E Γ x)
include v

theorem localList :
    PermList Γ (fun i => (x i).frame.localList.map (localAction (x i))) := by
  apply Word.congr v.generators
  intro i
  dsimp only
  rw [← (x i).frame.local_map,List.map_map]
  rfl

theorem splitCap : Num Γ (fun i => 2 ^ (C * (read (x i).p).degree)) :=
  (Cap.fixed_power v.budget C).congr fun i => by rw [← pow_mul,Nat.mul_comm]

variable (b : ∀ i, Split (x i).frame) (test : SplitMembership Γ x b)
include test

theorem ratios : Seed.Matches Γ
    (fun i => cosets ((b i).L.subgroupOf (x i).frame.K))
    (fun _ => QuotientGroup.mk 1) (fun i => localAction (x i)) := by
  intro β Δ e k he g r hg hr
  have hn := v.degree.pull e k he
  have ht : Scan.Table Δ (fun i => localAction (x (e i)) (g i * (r i)⁻¹)) := by
    apply Word.congr (hg.mul (hr.inv hn) hn)
    intro i
    dsimp only
    rw [map_mul,map_inv]
  apply (test e k he (fun i => g i * (r i)⁻¹) ht).congr
  intro i
  exact congrArg bit (propext
    (cosets_iff ((b (e i)).L.subgroupOf (x (e i)).frame.K) (g i) (r i)).symm)

theorem partition_tails :
    PermList Γ (fun i => (b i).partition.tails.map (localAction (x i))) := by
  let : ∀ i, Finite (x i).frame.K := fun i =>
    Finite.of_injective (localAction (x i))
      ((faithful _).comp (x i).frame.K.subtype_injective)
  exact Solvable.Selection.tails_word
    (fun i => (b i).L.subgroupOf (x i).frame.K) (fun i => localAction (x i))
    (fun i => (x i).frame.localList) (fun i => (b i).test) (fun i => (b i).mem)
    v.degree v.splitCap v.localList (fun i => (b i).index) (v.ratios b test)

theorem partition_gens :
    PermList Γ (fun i => (b i).partition.gens.map (localAction (x i))) := by
  let : ∀ i, Finite (x i).frame.K := fun i =>
    Finite.of_injective (localAction (x i))
      ((faithful _).comp (x i).frame.K.subtype_injective)
  exact Solvable.Selection.small_word
    (fun i => (b i).L.subgroupOf (x i).frame.K) (fun i => localAction (x i))
    (fun i => (x i).frame.localList) (fun i => (b i).test) (fun i => (b i).mem)
    v.degree v.splitCap v.localList (fun i => (b i).index) (v.ratios b test)

theorem seed :
    PermList Γ (fun i => (b i).seed.l.map (action (read (x i).p))) := by
  have hg : PermList Γ (fun i => ((b i).partition.gens.map (x i).frame.K.subtype).map
      (action (read (x i).p))) := by
    apply Word.congr (v.partition_gens b test)
    intro i
    dsimp only
    rw [List.map_map]
    rfl
  apply Word.congr (hg.compressed v.degree)
  intro i
  exact congrArg (Codec.permutation _).list.put
    (Window.compress_map (action (read (x i).p)) (faithful _) (read (x i).p).D.correct
      groupMember_spec _)

end Visible
end GI.RAM.Auxiliary.SingleExponential.Adaptive

module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Reply
public import Isomorphism.First.Alternative.Short.Number.Program
public import Isomorphism.First.Caller.Resolve.Interface

@[expose] public section

/-!
# Restoring the numbered wreath request

The short-packet reader displays the top and auxiliary factors on
separate domains. Merge each pair of rows in its original position.
The block swaps are unchanged and every generator and representative
is sent in its original order.
-/

noncomputable section

namespace GI.SingleExponential.Table

open GI.RAM GI.RAM.Formula GI.RAM.ShortRead GI.RAM.First.Image
open GI.Faithful GI.Tables GI.Faithful.Ordinary.Table
open GI.Quartic.TableRAM

private theorem mapped_single {G H : Type} [Group G] [Group H] (f : G →* H) {q : ℕ}
    (i : Fin q) (g : G) :
    Wreath.map (Fin q) f (Wreath.singleMap G _ i g) = Wreath.singleMap H _ i (f g) := by
  refine Wreath.ext ?_ rfl
  funext j
  change f (Pi.mulSingle (M := fun _ => G) i g j) =
    Pi.mulSingle (M := fun _ => H) i (f g) j
  by_cases e : j = i
  · rw [e,Pi.mulSingle_eq_same,Pi.mulSingle_eq_same]
  rw [Pi.mulSingle_eq_of_ne e,Pi.mulSingle_eq_of_ne e,map_one]

private theorem mapped_block {G H : Type} [Group G] [Group H] (f : G →* H) {q : ℕ}
    (π : Equiv.Perm (Fin q)) :
    Wreath.map (Fin q) f (Wreath.blockMap G _ π) = Wreath.blockMap H _ π :=
  Wreath.ext (funext fun _ => map_one f) rfl

theorem mapped_generators {G H : Type} [Group G] [Group H] (f : G →* H)
    (l : List G) (q : ℕ) :
    (Wreath.generators q l).map (Wreath.map (Fin q) f) = Wreath.generators q (l.map f) := by
  simp only [Wreath.generators,List.map_flatMap,List.map_append,List.map_map,Function.comp_def,
    mapped_single,mapped_block]

section

variable {G : Type} [Group G] {k s : ℕ} (R : Numbered k s G) (w : Tables.Question k G)

theorem ambient_forward :
    ((w.problem.group (addAuxiliary R w.extra)).gens.map (forward R w)) =
      (request R w).numbered.gens := by
  rw [forward,WreathRequest.group,addAuxiliary]
  dsimp only
  erw [mapped_generators]
  simp only [Short.numbered,request,Ordinary.Table.top,Ordinary.Table.cover,productGenerators,
    List.map_append,List.map_map,Function.comp_def]
  apply congrArg (Wreath.generators _)
  apply congrArg₂ List.append
  · rfl
  apply List.map_congr_left
  intro x _
  exact Prod.ext (map_one R.equiv) rfl

theorem back_list (l : List w.problem.Source) :
    (l.map (forward R w)).map (backward R w) = l := by
  rw [List.map_map,show (backward R w) ∘ (forward R w) = id from funext (inverse R w)]
  exact List.map_id _

theorem back_coset (a : GeneratorCoset w.problem.Source) :
    (a.project (forward R w)).project (backward R w) = a := by
  simp only [GeneratorCoset.project,back_list,inverse R w _]

end

variable {α : Type} {Γ : Context α} {k s : α → ℕ} {G : α → Type} [∀ i, Group (G i)]
    (R : ∀ i, Numbered (k i) (s i) (G i)) (w : ∀ i, Tables.Question (k i) (G i))

theorem merged_coset (sh : Shape Γ (fun i => request (R i) (w i)))
    (a : ∀ i, GeneratorCoset (w i).problem.Source)
    (h : Word Γ (fun i => Pullback.coset (request (R i) (w i)).onSource
      ((a i).project (forward (R i) (w i))))) :
    Word Γ (fun i => Pullback.coset
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action (a i)) := by
  let v := fun i => (a i).project (forward (R i) (w i))
  obtain ⟨gs,rep⟩ := Pullback.parts (fun i => (request (R i) (w i)).onSource) v sh.degree h
  have out : Word Γ (fun i => Pullback.coset
      ((w i).problem.group (addAuxiliary (R i) (w i).extra)).action
        ((v i).project (backward (R i) (w i)))) :=
    Word.append (mergeList R w sh (fun i => (v i).generators) gs)
      (merge R w sh (fun i => (v i).rep) rep)
  exact out.congr fun i => congrArg (Pullback.coset _) (back_coset (R i) (w i) (a i))

theorem merged_raw (h : Word Γ (fun i => (request (R i) (w i)).encode)) :
    Word Γ (fun i => (w i).problem.raw (addAuxiliary (R i) (w i).extra)) := by
  let r := fun i => request (R i) (w i)
  obtain ⟨t,l⟩ := parseShort (r := r) h
  have sh := shape (r := r) t l
  have deg := sh.blocks.add (sh.blocks.mul (sh.top.add sh.small))
  have gs := mergeList R w sh (fun i => (r i).numbered.gens) (ambient sh t l)
  have left := merged_coset R w sh (fun i => (w i).problem.left)
    (sh.coset (fun i => (r i).left) t.left l.left)
  have right := merged_coset R w sh (fun i => (w i).problem.right)
    (sh.coset (fun i => (r i).right) t.right l.right)
  apply (deg.put.append (Word.append gs (left.append right))).congr
  intro i
  dsimp only [r]
  rw [← ambient_forward,back_list]
  rfl

end GI.SingleExponential.Table

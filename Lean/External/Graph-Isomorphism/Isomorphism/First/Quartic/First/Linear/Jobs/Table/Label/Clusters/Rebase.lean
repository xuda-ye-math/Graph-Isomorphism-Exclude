module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Align

@[expose] public section

/-!
# Rebasing a short wreath comparison

The homomorphism on the block product commutes with adjoining
an empty factor. Validity of the received answer places its entire
coset in the image. Reading and projecting it therefore preserves
the representative and every generator in order.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Labelled.Clusters

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.RAM.First.Quartic
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.RAM.First.Labels
open GI.Faithful GI.Tables GI.Tables.Label GI.Tables.Fixed
open Interpreter (Access Leaf)
open Subsets (Place Permit RunsAt)

namespace Rebase

variable {G H : Type} [Group G] [Group H] {d s : ℕ} {R : Numbered d s G}
    (S : Scope R H) (w : WreathRequest d H)

abbrev map (q : ℕ) := Wreath.map (Fin q) S.embed

abbrev sent : WreathRequest d G :=
  ⟨w.q,w.positive,w.short,w.left.project (map S w.q),w.right.project (map S w.q)⟩

theorem coset (a : GeneratorCoset w.Source) :
    (a.project (map S w.q)).project (sent S w).includeBase =
      (a.project w.includeBase).project (S.sendWreath w.overBase) := by
  apply congrArg₂ GeneratorCoset.mk
  · exact (List.map_map (f := ⇑(map S w.q)) (g := ⇑(sent S w).includeBase)
      (l := a.generators)).trans
      (List.map_map (f := ⇑w.includeBase) (g := ⇑(S.sendWreath w.overBase))
        (l := a.generators)).symm
  rfl

theorem question : (sent S w).overBase = S.rebase w.overBase := by
  change (⟨noExtra d,⟨w.q,w.positive,w.short,
    (w.left.project (map S w.q)).project (sent S w).includeBase,
    (w.right.project (map S w.q)).project (sent S w).includeBase⟩⟩ : Question d G) = _
  rw [coset S w,coset S w]
  rfl

theorem numbered (q : ℕ) (g : Wreath H (Fin q)) :
    Blocks.number R q (map S q g) = Blocks.number S.base q g := by
  apply Equiv.ext
  intro i
  obtain ⟨x,rfl⟩ := (Wreath.blockNumbering q s).surjective i
  cases x with
  | inl i => exact (Blocks.number_top R _ i).trans (Blocks.number_top S.base g i).symm
  | inr p =>
    exact (Blocks.number_point R _ p.1 p.2).trans
      (Blocks.number_point S.base g p.1 p.2).symm

theorem enlarged (g : w.overBase.problem.Source) :
    Blocks.enlarged R w.q (S.sendWreath w.overBase g) = Blocks.enlarged S.base w.q g := by
  exact (Blocks.enlarged_eq R (q := w.q) (S.sendWreath w.overBase g)).trans
    ((numbered S w.q (Blocks.forget d w.q H g)).trans
      (Blocks.enlarged_eq S.base (q := w.q) g).symm)

theorem request_word (a : GeneratorCoset w.Source) :
    Pullback.coset (Blocks.number R (sent S w).q) (a.project (map S w.q)) =
      Pullback.coset (Blocks.number S.base w.q) a := by
  have h : ⇑(Blocks.number R w.q) ∘ ⇑(map S w.q) = ⇑(Blocks.number S.base w.q) :=
    funext (numbered S w.q)
  change Pullback.coset (Blocks.number R w.q) _ = _
  simp only [Pullback.coset,GeneratorCoset.project,List.map_map,h,numbered]

theorem inside (b : (S.rebase w.overBase).Reply) (good : (S.rebase w.overBase).Good s b) :
    (GeneratorCoset.interpret b).solutions ⊆ Set.range (S.sendWreath w.overBase) := by
  have h : (GeneratorCoset.interpret b).solutions =
      (w.overBase.problem.left.project (S.sendWreath w.overBase)).solutions ∩
      (w.overBase.problem.right.project (S.sendWreath w.overBase)).solutions := good.1
  rw [h,GeneratorCoset.project_correct]
  exact Set.inter_subset_left.trans (Set.image_subset_range _ _)

theorem send_read (b : (S.rebase w.overBase).Reply) (good : (S.rebase w.overBase).Good s b) :
    (S.readReply w.overBase b).map (GeneratorCoset.project (S.sendWreath w.overBase)) = b := by
  have h := inside S w b good
  cases b with
  | none => rfl
  | some z =>
    let f := S.sendWreath w.overBase
    let g := S.readWreath w.overBase
    have hr : ∀ y ∈ Set.range f, f (g y) = y := by
      rintro _ ⟨x,rfl⟩
      exact congrArg f (S.inverseWreath w.overBase x)
    change z.solutions ⊆ Set.range f at h
    have hrep := hr z.rep (h (mem_rightSet_self _ _))
    obtain ⟨_,_,sub,_⟩ := lift_coset_inside_image f (listGroup z.generators) z.rep h
    have hmap : (z.generators.map g).map f = z.generators := by
      rw [List.map_map]
      exact (List.map_congr_left (g := id) fun x hx =>
        hr x (sub (Subgroup.subset_closure hx))).trans (List.map_id _)
    change some ((z.lift g []).project f) = some z
    simp only [GeneratorCoset.project,GeneratorCoset.lift,List.append_nil,hrep,hmap]

theorem response (b : (S.rebase w.overBase).Reply) (good : (S.rebase w.overBase).Good s b) :
    (S.rebase w.overBase).problem.response (addAuxiliary R w.overBase.extra) b =
      w.overBase.problem.response (addAuxiliary S.base w.overBase.extra) (S.readReply w.overBase b) := by
  change Pullback.reply (Blocks.enlarged R w.q) b =
    Pullback.reply (Blocks.enlarged S.base w.q) (S.readReply w.overBase b)
  conv => lhs; rw [← send_read S w b good]
  cases S.readReply w.overBase b with
  | none => rfl
  | some z =>
    have h : ⇑(Blocks.enlarged R w.q) ∘ ⇑(S.sendWreath w.overBase) = ⇑(Blocks.enlarged S.base w.q) :=
      funext (enlarged S w)
    apply congrArg (Payload.cosetCodec _).option.put
    apply congrArg some
    apply congrArg₂ GeneratorCoset.mk
    · exact (List.map_map (l := z.generators) (f := ⇑(S.sendWreath w.overBase))
        (g := ⇑(Blocks.enlarged R w.q))).trans (congrArg (fun f => z.generators.map f) h)
    exact enlarged S w z.rep

end Rebase

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters


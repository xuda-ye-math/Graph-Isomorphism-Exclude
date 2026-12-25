module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Clusters.Clip
public import GIMachine.First.Adjusted.Grid
public import GIMachine.First.Adjusted.Scope

@[expose] public section

/-!
# The inner subset instance

Subtract the chosen translator from the representative of each
child cell. The stabilizer reader is applied to every resulting
coset, including entries that do not meet the action constraint.
The inner scope compresses the stabilizer generators once more.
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

namespace Fibre

variable (x : Fibre)

abbrev aligned : Aligned x.z.p.H :=
  ⟨x.z.p.n,x.z.p.m,x.z.p.ρ,x.z.p.σ,x.z.p.P,x.a,x.u,x.z.padded⟩

abbrev inner : Place :=
  ⟨x.D.x,x.D.hd,x.group,x.z.p.S.comp x.fixed⟩

abbrev shifted (i j : Fin x.q) := x.aligned.adjusted i j
abbrev restricted := x.aligned.restricted x.z.p.S

theorem shift_eq (i j : Fin x.q) :
    (x.shifted i j).map (GeneratorCoset.project x.D.base.action) = Adjusted.adjusted x.raw i j := by
  rw [shifted,Aligned.adjusted,Fixed.shift_project,map_inv]
  rfl

theorem restore_eq (y : Answer x.group) :
    (x.aligned.restore x.z.p.S y).map (GeneratorCoset.project x.D.base.action) =
      Fixed.shift x.raw.shift (y.map (GeneratorCoset.project x.inner.base.action)) := by
  rw [Aligned.restore,Fixed.shift_project]
  exact congrArg (Fixed.shift x.raw.shift) (x.fixed.send_project y)

end Fibre

namespace Enabled

variable {α : Type} {Γ : Context α} {x : α → Fibre} (k : Enabled Γ x)

include k

theorem inner : Subsets.Data Γ (fun i => (x i).inner) := by
  refine ⟨k.size,?_,k.ambient⟩
  have gs : PermList Γ (fun i => (x i).fixed.base.gens.map (x i).fixed.base.action) := by
    apply Word.congr (First.Direct.Extension.left k.size k.arity k.reduced)
    intro i
    dsimp only [Fibre.columns]
    rw [List.map_map]
    rfl
  apply Word.congr (gs.compressed k.size)
  exact fun i => congrArg (Codec.permutation _).list.put
    (Fibers.compress_map (x i).inner.S.raw (x i).inner.S.gens).symm

theorem shifted : Word Γ (fun i => (x i).D.grid (x i).shifted) := by
  apply (Adjusted.adjusted_word (v := fun i => (x i).raw) k.raw).congr
  intro i
  exact congrArg (Tables.Packet.matrixCodec (x i).D.x.s (x i).q).put
    (funext fun a => funext fun b => ((x i).shift_eq a b).symm)

theorem restricted : Word Γ (fun i => (x i).inner.grid (x i).restricted) := by
  apply grid_word (p := fun i => (x i).inner) k.arity (fun i => (x i).restricted)
  intro β Δ e inc a b ha hb
  have sub := k.weaken inc
  have cell := Restrict.cell_word sub.size sub.arity sub.shifted ha hb
  have selected : Word Δ (fun i => (x (e i)).D.wire
      ((x (e i)).shifted (a i) (b i))) :=
    cell.congr (fun i => (x (e i)).D.grid_get _ (a i) (b i))
  have motion : LabelScheme.Actions Δ (fun i => (x (e i)).D.base)
      (fun i => (x (e i)).z.p.σ) :=
    ⟨sub.size,sub.m,sub.toKnown.parentColumns⟩
  exact Clip.reply motion (fun i => (x (e i)).a) sub.left
    (fun i => (x (e i)).shifted (a i) (b i)) selected

theorem restore (y : ∀ i, Answer (x i).group)
    (h : Word Γ (fun i => (x i).inner.wire (y i))) :
    Word Γ (fun i => (x i).D.wire ((x i).aligned.restore (x i).z.p.S (y i))) := by
  have raw : Word Γ (fun i => (x i).raw.encode ++ []) :=
    k.raw.congr (fun _ => (List.append_nil _).symm)
  have t := Adjusted.transporter_word raw
  apply (Adjusted.shift_word false k.size t h).congr
  intro i
  change Adjusted.shift false _ _ (Meet.tag ((y i).map (GeneratorCoset.project
    (x i).inner.base.action))) = Meet.tag _
  rw [Adjusted.shift_eq,(x i).restore_eq]
  rfl

end Enabled

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters


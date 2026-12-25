module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Program
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Interpreter.Leaf
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Gather

@[expose] public section

/-!
# Matrix encoding in the local scope

The two finite scans are in row-major order. Their nested counted
output is exactly the packet format used for subsequent cell reads.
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

variable {α : Type} {Γ : Context α} {p : α → Place} {n : α → ℕ}

theorem grid_word (hn : Num Γ n) (c : ∀ i, Cells (p i).H (n i))
    (cell : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ a b : ∀ i, Fin (n (e i)), Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
        Word Δ (fun i => (p (e i)).wire (c (e i) (a i) (b i)))) :
    Word Γ (fun i => (p i).grid (c i)) := by
  let m := fun z : Σ i, Fin (n i) => n z.1
  let w := fun i => (Payload.cosetCodec (p i).x.s).option
  let a := fun i x y => (c i x y).map (GeneratorCoset.project (p i).base.action)
  apply Restrict.vector_word (c := fun i => (w i).vector (n i)) (f := a) hn
  apply Restrict.vector_word (c := fun z => w z.1)
    (f := fun z => a z.1 z.2) (hn.liftFin n)
  exact cell (Δ := (Γ.bindFin n).bindFin m) (fun z => z.1.1) ⟨some ∘ some,fun _ _ => rfl⟩
    (fun z => z.1.2) Sigma.snd ((Num.finIndex Γ n).liftFin m) (Num.finIndex (Γ.bindFin n) m)

theorem matrix_used (D : Place) {n : ℕ} (call : Fin n → Fin n → D.Cmd)
    (a b : Fin n) (q : D.x.Request) (h : D.used (call a b) q) : D.used (matrix call) q := by
  change q ∈ (matrix call).requests D.x.f
  rw [matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests]
  exact List.mem_flatMap.mpr ⟨(a,b),Layer.pairs_mem a b,h⟩

theorem matrix_program (hn : Num Γ n) (call : ∀ i, Fin (n i) → Fin (n i) → (p i).Cmd)
    (live : SessionPort.Plain Γ (fun i => (p i).x) (fun i => (p i).used (matrix (call i))))
    (solve : ∀ {β : Type} {Δ : Context β} (e : β → α), Inclusion Γ Δ e →
      ∀ a b : ∀ i, Fin (n (e i)), Num Δ (fun i => (a i).val) → Num Δ (fun i => (b i).val) →
        Permit Δ (fun i => p (e i)) (fun i => call (e i) (a i) (b i)) →
        RunsAt Δ (fun i => p (e i)) (fun i => call (e i) (a i) (b i))) :
    Plays Γ (fun i => (p i).visible (matrix (call i)))
      (fun i => (p i).grid ((matrix (call i)).run (p i).x.f)) := by
  let l := fun i a b => (p i).visible (call i a b)
  let y := fun i a b => (p i).out (call i a b)
  have cell : Batch.Pairs Γ l y := by
    intro β Δ e r val a b ha hb
    have inc : Inclusion Γ Δ e := ⟨r,val⟩
    exact solve e inc a b ha hb ((live.weaken inc).restrict _
      (fun i => matrix_used (p (e i)) (call (e i)) (a i) (b i)))
  apply (Plays.square hn cell).congr
  · intro i
    change _ = ((matrix (call i)).requests (p i).x.f).flatMap (p i).x.script
    rw [matrix,Query.requests_bind,Query.requests,List.append_nil,Collect.requests,
      List.flatMap_assoc]
    rfl
  intro i
  have e : (matrix (call i)).run (p i).x.f =
      (fun a b => (call i a b).run (p i).x.f) :=
    funext fun a => funext fun b => matrix_apply (call i) (p i).x.f a b
  rw [e]
  exact Batch.packed_grid (p i).base (fun a b => (call i a b).run (p i).x.f)

end GI.Quartic.TableRAM.Primitive.Labelled.Clusters


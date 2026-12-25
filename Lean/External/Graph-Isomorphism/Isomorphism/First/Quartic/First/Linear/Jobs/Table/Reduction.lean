module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prices

@[expose] public section

/-!
# From transitive packets to arbitrary numbered tables

Restriction starts anew at each original row. After the local execution
the outer loop applies the specified intersection to its accumulator.
On an empty matrix the loop has no turns and the initial coset survives.
-/

noncomputable section

namespace GI.Quartic.TableRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables GI.Quartic.OrdinaryRAM.Regular.Layers

variable {α β : Type} {Γ : Context α} {x : α → Session} {k : ℕ} {r : Rates}

structure Header (Γ : Context α) (x : α → Session) : Prop where
  degree : Num Γ (fun i => (x i).d)
  scale : Num Γ (fun i => workScale (x i).d)
  input : Word Γ (fun i => (x i).input)

theorem Header.weaken (h : Header Γ x) {Δ : Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Header Δ (fun i => x (e i)) :=
  ⟨h.degree.pull e inc.port inc.value,h.scale.pull e inc.port inc.value,
    h.input.pull e inc.port inc.value⟩

theorem Header.reindex (h : Header Γ x) (e : β → α) :
    Header (Γ.reindex e) (fun i => x (e i)) := h.weaken ⟨id,fun _ _ => rfl⟩

namespace Session.Board

variable {z : Session} (b : z.Board)

abbrev solve (hd : 5 ≤ z.d) (U : PrimitiveService z.r z.d k) : z.Plan :=
  (Hierarchy.build z.R.gens z.R.generated b.action b.positive b.transitive).run z.R z.t
    ((by decide : 1 ≤ 5).trans hd) U b.bounded b.cell

end Session.Board

variable (M : ∀ d, 5 ≤ d → PrimitiveService r d k)

/-- The formula to run one transitive table receives its current
packet. The port is restricted to the log of this particular row. -/
def TransitiveRuns : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Session) (hd : ∀ i, 5 ≤ (x i).d)
    (U : ∀ i, PrimitiveService (x i).r (x i).d k),
    (∀ i, (x i).r = r) → (∀ i, HEq (U i) (M (x i).d (hd i))) →
    Header Γ x → ∀ b : ∀ i, (x i).Board, Word Γ (fun i => (b i).word) →
    Ready Γ x (fun i => (b i).solve (hd i) (U i)) →
    Executes Γ x (fun i => (b i).solve (hd i) (U i))

theorem reduction (price : ∀ d hd, (M d hd).Priced) (row : TransitiveRuns M) :
    Computes (fun d hd => (M d hd).reduction ((by decide : 1 ≤ 5).trans hd)) where
  priced d hd := (M d hd).reduction_priced _ (price d hd)
  execute := by
    intro α Γ x U hd rate actual degree scale input valid port
    let h := fun i => (by decide : 1 ≤ 5).trans (hd i)
    let y := fun i => (x i).inner (rate i)
    let m := fun i => M (x i).d (hd i)
    obtain ⟨base,hn⟩ := read (x := x) input
    have top : Ready Γ x (fun i => (U i).expand (x i).R (x i).t) :=
      ⟨base,port,valid⟩
    have data : Header Γ y := ⟨degree,scale,input⟩
    apply Executes.outside rate h m U actual
    apply combine (x := y) h (fun i => (m i).orbitCalls (h i) (x i).R (x i).t)
      hn (Ready.inside rate h m U actual top)
    intro β Δ e inc j pos ready
    have info := data.weaken inc
    exact row (fun i => y (e i)) (fun i => hd (e i)) (fun i => m (e i))
      (fun _ => rfl) (fun _ => HEq.rfl) info
      (fun i => (y (e i)).initial (j i)) (initialWord j info.input pos) ready

end GI.Quartic.TableRAM


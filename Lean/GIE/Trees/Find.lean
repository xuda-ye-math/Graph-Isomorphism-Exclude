module

public import GIE.Trees.Choice

@[expose] public section

/-! # All tentative decompositions and the first common success are polynomial -/

noncomputable section
namespace GIE.Trees

open GI GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image
open GI.RAM.First.Quartic.LabelScheme GI.RAM.First.Labels
open GIE.Wire

variable {α : Type} {Γ : Context α} {n m : α → ℕ}
open GI.RAM.First.Quartic.Inflation GIE.Arrays GIE.Machine GI.FiniteAlgebra.Transport

variable {t : α → ℕ}
open GIE.Transport GIE.Records GIE.Columns Equiv GI.RAM.Quartic
variable {k : α → ℕ}
variable {b : α → ℕ} {G H : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)]
open GIE.Labels GIE.Closure
open GIE.Boundary
open GIE.Pieces GIE.Cores

variable {G : ∀ i, Ink (n i)} {s : ∀ i, Layer (n i)} {x y : ∀ i, Fin (n i)}

theorem degree_num (h : Num Γ b) : Num Γ (fun i => degree (b i)) :=
  ((((h.mul h).mul h).mul h).mul h).congr fun _ => by simp [degree,pow_succ]

namespace PairInput

def input (u : PairInput) := Codec.nat.put u.n ++ Arrays.code (fun s => (u.ink s).code)

variable {f : α → PairInput}

structure Known (Γ : Context α) (f : α → PairInput) : Prop where
  size : Num Γ (fun i => (f i).n)
  data : View Γ (fun i s => ((f i).ink s).code)

theorem read (w : Word Γ (fun i => (f i).input)) : Known Γ f :=
  ⟨(readNat w).1,(readNat w).2⟩

namespace Known

theorem write (a : Known Γ f) : Word Γ (fun i => (f i).input) :=
  a.size.put.append a.data

theorem lift (a : Known Γ f) (m : α → ℕ) :
    Known (Γ.bindFin m) (fun z => f z.1) := ⟨a.size.liftFin m,a.data.lift m⟩

theorem side (a : Known Γ f) {s : α → Fin 2} (h : Num Γ (fun i => (s i).val)) :
    Ink.Known Γ (fun i => (f i).ink (s i)) :=
  Ink.read (a.data.get (j := s) h)

theorem trial (a : Known Γ f) (hb : Num Γ b) : Truth Γ (fun i => (f i).trial (b i)) := by
  let r := fun _ : α => 2
  apply Truth.all (Num.const _ 2)
    (F := fun i s => ((f i).ink s).Pass (b i) (degree (b i)) 0)
  exact ((a.lift r).side (s := Sigma.snd) (Num.finIndex Γ r)).test
    (hb.liftFin r) ((degree_num hb).liftFin r) (.const _ 0) (Settings.zero _ _)

theorem choice (a : Known Γ f) : Num Γ (fun i => (f i).choice.b) := by
  let r i := (f i).n+1
  have h := (a.lift r).trial ((Num.finIndex Γ r).add (.const _ 2))
  have v := Machine.first_num (m := r)
    (Q := fun i j => (f i).trial (j.val+2)) (fun i => (f i).exists_trial)
    (a.size.add (.const _ 1)) h
  exact v.add (.const _ 2)

end Known
end PairInput

namespace Round

def input (u : Round) := pair (u.toSettings.word u.n) u.toPairInput.input

variable {f : α → Round}

structure Known (Γ : Context α) (f : α → Round) : Prop where
  plan : Settings.Known Γ (fun i => (f i).n) (fun i => (f i).toSettings)
  body : PairInput.Known Γ (fun i => (f i).toPairInput)

theorem read (w : Word Γ (fun i => (f i).input)) : Known Γ f :=
  ⟨Settings.read (readPair w).1,PairInput.read (readPair w).2⟩

theorem Known.write (a : Known Γ f) : Word Γ (fun i => (f i).input) :=
  writePair a.plan.write a.body.write

theorem Known.lift (a : Known Γ f) (m : α → ℕ) :
    Known (Γ.bindFin m) (fun z => f z.1) :=
  ⟨a.plan.lift m,a.body.lift m⟩

theorem choose : Transform PairInput.input (fun u => u.choice.input) :=
  fun f w => by
    have x := (PairInput.read (f := f) w).choice
    exact Known.write (f := fun i => (f i).choice)
      ⟨⟨x,degree_num x,.const _ 0,Settings.zero _ _⟩,PairInput.read w⟩

end Round

end GIE.Trees

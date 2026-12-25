module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Prefix.Port
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Label.Frontier.Gather
public import Isomorphism.Quartic.Affine.Recognize.Candidates
public import GIMachine.First.Affine.Chart.Install
public import GIMachine.First.Affine.Chart.Letters.Job
public import GIMachine.First.Affine.Radical.Result
public import GIMachine.First.Affine.Refine.Program
public import GIMachine.First.Affine.Prepare
public import GIMachine.First.Atom.General.Result

@[expose] public section

/-!
# Reading the radical and its lower chief series

All inputs are obtained from the transported point matrix and the
original table packet. The exceptional automorphism estimate is used
only in the correctness proof of the existing ordered locator. Neither
a chief series nor a coordinate system is given to the machine.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Primitive.Abelian

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Radical
open Labelled.Subsets (Place Permit RunsAt)

variable {r : Rates} {a : ℕ}

abbrev Family (a : ℕ) := ∀ d, 5 ≤ d → Simple.ExceptionalAut.{0} d a

theorem centralizers (r : Rates) (aut : Family a) : Affine.CentralizerComputer r aut :=
  Affine.Chart.of_action r aut (Affine.Chart.with_letters r aut
    (Affine.Chart.Letters.computerWith Affine.Chart.Locate.candidatesComputer aut))

theorem radical (r : Rates) (aut : Family a) : Affine.RadicalComputer r aut :=
  Affine.RadicalRun.computer r aut Atom.generalFinder (centralizers r aut)

theorem refinement : Affine.RefinementComputer := ⟨Affine.Refine.ordered⟩

structure Source (r : Rates) (a : ℕ) where
  d : ℕ
  hd : 5 ≤ d
  aut : Simple.ExceptionalAut.{0} d a
  x : ImageTask d 10
  F : Fixed.First x
  abelian : IsMulCommutative F.U

namespace Source

variable (y : Source r a)

abbrev prepared := (Prefix.engine r y.hd y.aut).build y.x y.F y.abelian
abbrev z := y.prepared.z
abbrev tree := y.prepared.tree

theorem located (aut : Family a) :
    Affine.Located (Affine.locator r aut y.hd) y.z.toState :=
  Affine.result_located r aut y.hd y.x

def ofScene (z : Scene r a) (h : IsMulCommutative z.factor.U) : Source r a :=
  ⟨z.d,z.hd,z.aut,z.image,z.factor,h⟩

end Source

variable {α β : Type} {Γ : Context α} {z : α → Scene r a}

theorem read (v : Visible Γ z) : Affine.Data Γ (fun i => (z i).image) := by
  have ambient : PermList Γ (fun i => (z i).image.gens.map (z i).image.P.subtype) :=
    (v.image.afterFields (Num.const _ 1)).congr (fun _ => Restrict.after_one _ _)
  exact ⟨⟨v.rows,v.threshold,ambient⟩,v.degree,(Num.const Γ 16).add v.input.length,
    v.toHeader.price (fun i => (z i).hd)⟩

structure Given (Γ : Context α) (y : α → Source r a) : Prop where
  data : Affine.Data Γ (fun i => (y i).x)
  scale : Num Γ (fun i => workScale (y i).d)
  profile : Word Γ (fun i => Affine.profile (y i).z.toState)

variable {y : α → Source r a}

theorem Given.weaken (k : Given Γ y) {Δ : Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Given Δ (y ∘ e) where
  data := ⟨⟨k.data.size.pull e inc.port inc.value,k.data.bound.pull e inc.port inc.value,
    Word.pull k.data.ambient e inc.port inc.value⟩,k.data.degree.pull e inc.port inc.value,
    k.data.measure.pull e inc.port inc.value,k.data.scale.pull e inc.port inc.value⟩
  scale := k.scale.pull e inc.port inc.value
  profile := k.profile.pull e inc.port inc.value

theorem prepared (v : Visible Γ z) (aut : Family a)
    (h : ∀ i, IsMulCommutative (z i).factor.U) :
    Given Γ (fun i => Source.ofScene (z i) (h i)) :=
  ⟨read v,v.scale,(radical r aut).run (fun i => (z i).hd) (fun i => (z i).image) (read v)⟩

theorem Given.base (k : Given Γ y) :
    Image.Given Γ (fun i => (y i).x) (fun i => (y i).z.base) :=
  Affine.base_given (fun i => (y i).x) (fun i => (y i).z.toState) k.data.size k.profile

theorem Given.series (k : Given Γ y) : Word Γ (fun i => Affine.series (y i).tree) :=
  refinement.ordered (fun i => (y i).x) (fun _ => Prefix.jointRates r a)
    (fun _ => Prefix.splitRates r a) (fun i => (y i).z.base)
    (fun i => Prefix.strict_bot (y i).z (y i).F (y i).abelian)
    (fun i => (y i).z.toState.small (y i).F (y i).abelian) k.data.toData k.base

end GI.Quartic.TableRAM.Primitive.Abelian


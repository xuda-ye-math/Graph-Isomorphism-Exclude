module

public import GIMachine.Quartic.Affine.Height.Interface
public import GIMachine.First.Atom.General.Result
public import GIMachine.Quartic.Affine.Nonprincipal.Head

@[expose] public section

/-!
# Testing simple chief sections

A perfect step provides a candidate with a marked seed. Its section
is simple exactly when the normal closure of the seed and denominator
fills the upper group. All generators use the original point numbers.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

open Formula Image GI.Height.Compute GI.Vector.Affine.Search

abbrev Trial (v : Atom.View) := Candidate v.G (Fintype.card v.X)
abbrev Hit (v : Atom.View) := Factor v.G (Fintype.card v.X)

section One

variable (v : Atom.View) (x : Trial v)

theorem gens_eq :
    x.gens.map (v.restrict x.U).act = x.upper.gens.map v.act :=
  Atom.Route.visible_full _ _ _ _

theorem low_eq :
    x.low.map (v.restrict x.U).act = x.lower.gens.map v.act := by
  erw [Candidate.low,List.map_map]
  exact Atom.Route.visible_full v x.B x.lower.gens x.lower.generated

theorem closure (w : Atom.View) (s t : List w.G) (hs : listGroup s = ⊤) :
    listGroup (s.map w.act) ≤ listGroup (Image.normal (s.map w.act) (t.map w.act)) ↔
    Subgroup.normalClosure {g | g ∈ t} = ⊤ := by
  have ht : (w.D.normal s t).map w.act = Image.normal (s.map w.act) (t.map w.act) :=
    Image.normal_map w.D.ρ w.D.faithful w.D.points w.D.covers w.act w.faithful w.size s t
  rw [← ht,listGroup_map,listGroup_map,Subgroup.map_le_map_iff_of_injective w.faithful,
    hs,w.D.normal_eq hs,top_le_iff]

theorem fills :
    listGroup (x.gens.map (v.restrict x.U).act) ≤
      listGroup (Image.normal (x.gens.map (v.restrict x.U).act)
        ((v.restrict x.U).act x.seed :: x.low.map (v.restrict x.U).act)) ↔
    IsSimpleGroup x.S := by
  have : Finite v.G := Finite.of_injective _ v.faithful
  exact (closure (v.restrict x.U) x.gens (x.seed :: x.low) x.generated).trans x.fills

end One

variable {α : Type} {Γ : Context α} (v : α → Atom.View) (x : ∀ a, Trial (v a))

theorem generators (hu : Nonprincipal.Given Γ v (fun a => (x a).upper)) :
    Shown Γ (fun a => (v a).restrict (x a).U) (fun a => (x a).gens) := by
  apply Word.congr hu
  exact fun a => congrArg (Codec.permutation (v a).n).list.put (gens_eq (v a) (x a)).symm

theorem denominator (hb : Nonprincipal.Given Γ v (fun a => (x a).lower)) :
    Shown Γ (fun a => (v a).restrict (x a).U) (fun a => (x a).low) := by
  apply Word.congr hb
  exact fun a => congrArg (Codec.permutation (v a).n).list.put (low_eq (v a) (x a)).symm

theorem simple (hn : Num Γ (fun a => (v a).n))
    (hb : Nonprincipal.Given Γ v (fun a => (x a).lower))
    (hu : Nonprincipal.Given Γ v (fun a => (x a).upper))
    (ha : Scan.Table Γ (fun a => (v a).act (x a).seed.val)) :
    Num Γ (fun a => bit (IsSimpleGroup (x a).S)) := by
  have hg := generators v x hu
  have hl := denominator v x hb
  apply (hg.included (hg.normal (hl.cons ha) hn) hn).congr
  exact fun a => congrArg bit (propext (fills (v a) (x a)))

end GI.RAM.First.Quartic.Inflation.Affine.Height.Enumerate

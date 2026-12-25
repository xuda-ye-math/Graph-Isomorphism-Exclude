module

public import GIReduce.Table.Fixed.Prefix.Prepare
public import GIMachine.First.Image.Visible

@[expose] public section

/-!
# Numbered data of the affine branch

A chief interval is recorded by its upper endpoint, since its lower
endpoint is either the bottom or the preceding endpoint. The radical
state retains the ordered list of upper subgroups of the socle columns.
The original domain and the locator determine their coordinate actions.
-/

namespace GI.RAM.First.Affine

open GI.Tables.Fixed
open GI.Faithful (Perm)

variable {d k a : ℕ} {x : ImageTask d k} {B U : Node x}

def visible (U : Node x) := U.gens.map x.P.subtype

def node (U : Node x) := (Codec.permutation x.b).list.put (visible U)

def chain : {B U : Node x} → Prefix B U → List (List (Perm x.b))
  | _, U, .one _ => [visible U]
  | _, _, .join low high => chain low ++ chain high

def series (T : Prefix B U) := (Codec.permutation x.b).list.list.put (chain T)

def markers (z : Radical.State x a) := z.columns.map fun c => visible c.upper

def profile (z : Radical.State x a) :=
  node z.base ++ (Codec.permutation x.b).list.list.put (markers z)

def description (P : Prefix.Prepared x a) :=
  Codec.nat.put x.b ++ (series P.tree ++ profile P.z.toState)

end GI.RAM.First.Affine


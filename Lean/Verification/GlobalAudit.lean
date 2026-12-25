module

import all GIE.Model.Encoding
import all GIE.Model.Graphs
import all GIE.Model.Answers
import all GIE.Backend.Explicit
import all GIE.Backend.Cells
import all GIE.Backend.FourPoints
import all GIE.Integration.Explicit
import all GIE.Integration.Providers
import all GIE.Model.Bound
import all GIE.Graphs.Threshold
import all GIE.Labels.Rows
import all GIE.Labels.Weights
import all GIE.Labels.Reply
import all GIE.Labels.Enumeration
import all GIE.Labels.Forward
import all GIE.Labels.Boundary
import all GIE.Labels.Input
import all GIE.Labels.Expansion
import all GIE.Machine.Scale
import all GIE.Machine.Loop
import all GIE.Machine.Weights
import all GIE.Machine.Records
import all GIE.Transport.Separation
import all GIE.Transport.Detect
import all GIE.Transport.Moments
import all GIE.Transport.Coordinates
import all GIE.Transport.Gram
import all GIE.Transport.PrimeBound
import all GIE.Transport.Projection
import all GIE.Transport.CommonPrime
import all GIE.Transport.Spans
import all GIE.Transport.Pivots
import all GIE.Transport.Square
import all GIE.Transport.Names
import all GIE.Transport.Levels
import all GIE.Transport.Restriction
import all GIE.Transport.Action
import all GIE.Transport.Representation
import all GIE.Transport.Step
import all GIE.Transport.Pair
import all GIE.Backend.Refine
import all GIE.Backend.Acting
import all GIE.Backend.Space
import all GIE.Transport.Series
import all GIE.Slots.Independence
import all GIE.Slots.Field
import all GIE.Slots.Powers
import all GIE.Slots.Index
import all GIE.Slots.Classical
import all GIE.Slots.Forms
import all GIE.Slots.Catalog
import all GIE.Slots.Projective
import all GIE.Slots.Leaf
import all GIE.Integration.Services
import all GIE.Machine.Branch
import all GIE.Machine.Collect
import all GIE.Backend.Tables
import all GIE.Backend.Cover
import all GIE.Backend.Ports
import all GIE.Machine.Routine
import all GIE.Machine.For
import all GIE.Machine.Vector
import all GIE.Backend.Dispatch
import all GIE.Backend.Array
import all GIE.Backend.Translate
import all GIE.Backend.Shift
import all GIE.Vectors.Induced
import all GIE.Vectors.Simple
import all GIE.Vectors.Read
import all GIE.Vectors.Positive
import all GIE.Integration.Coprime
import all GIE.Vectors.All
import all GIE.Vectors.Program
import all GIE.Vectors.Screen
import all GIE.Vectors.Range
import all GIE.Vectors.Query
import all GIE.Vectors.Average
import all GIE.Vectors.Select
import all GIE.Vectors.Selected
import all GIE.Backend.Diagonal
import all GIE.Backend.Simultaneous
import all GIE.Machine.First
import all GIE.Vectors.ArrowWord
import all GIE.Vectors.Visible
import all GIE.Vectors.Iterate
import all GIE.Vectors.Advance
import all GIE.Vectors.Minimal
import all GIE.Columns.Two
import all GIE.Columns.Four
import all GIE.Columns.Set
import all GIE.Columns.Roster
import all GIE.Columns.Support
import all GIE.Columns.Trim
import all GIE.Columns.Compact
import all GIE.Columns.Array
import all GIE.Columns.Test
import all GIE.Columns.Prime
import all GIE.Columns.Basis
import all GIE.Columns.Shift
import all GIE.Columns.Indices
import all GIE.Columns.Packet
import all GIE.Columns.Units
import all GIE.Machine.Init
import all GIE.Backend.Second
import all GIE.Subsets.Input
import all GIE.Subsets.Live
import all GIE.Subsets.Build
import all GIE.Subsets.Run
import all GIE.Subsets.State
import all GIE.Subsets.Program
import all GIE.Integration.Subsets
import all GIE.Machine.Unique
import all GIE.Machine.RecordLists
import all GIE.Records.Blocks
import all GIE.Records.Join
import all GIE.Records.Mass
import all GIE.Records.Pack
import all GIE.Records.Totals
import all GIE.Records.Encode
import all GIE.Records.Binary
import all GIE.Records.Recode
import all GIE.Nested.Letters
import all GIE.Nested.Induced
import all GIE.Nested.Compare
import all GIE.Nested.Request
import all GIE.Nested.Read
import all GIE.Nested.Lookup
import all GIE.Nested.Visible
import all GIE.Nested.Second
import all GIE.Nested.Program
import all GIE.Records.Coset
import all GIE.Records.Translate
import all GIE.Tuples.Positions
import all GIE.Tuples.Records
import all GIE.Tuples.Encode
import all GIE.Tuples.Program
import all GIE.Tuples.Coset
import all GIE.Tuples.Translate
import all GIE.Integration.Records
import all GIE.Backend.Identity
import all GIE.Machine.Pair
import all GIE.Hypergraph.Edges
import all GIE.Hypergraph.Pairs
import all GIE.Hypergraph.Input
import all GIE.Hypergraph.Extraction
import all GIE.Hypergraph.Program
import all GIE.Hypergraph.Size
import all GIE.Hypergraph.Incidence
import all GIE.Hypergraph.Price
import all GIE.Integration.Hypergraph
import all GIE.Closure.Count
import all GIE.Closure.Iteration
import all GIE.Closure.Refine
import all GIE.Closure.Stable
import all GIE.Closure.Equivariance
import all GIE.Closure.Histogram
import all GIE.Closure.Graphs
import all GIE.Closure.Formula
import all GIE.Closure.Update
import all GIE.Closure.Compute
import all GIE.Arrays.Basic
import all GIE.Arrays.Grid
import all GIE.Arrays.Predicates
import all GIE.Arrays.Index
import all GIE.Arrays.Packing
import all GIE.Occurrences.Rank
import all GIE.Occurrences.Lifts
import all GIE.Occurrences.Kernel
import all GIE.Occurrences.Numbered
import all GIE.Occurrences.Split
import all GIE.Candidates.Base
import all GIE.Occurrences.Lookup
import all GIE.Occurrences.Swaps
import all GIE.Candidates.Read
import all GIE.Lift.Batch
import all GIE.Lift.Refinement
import all GIE.Lift.Words
import all GIE.Lift.Request
import all GIE.Lift.Output
import all GIE.Lift.Routine
import all GIE.Lift.Stamp
import all GIE.Lift.Signature
import all GIE.Lift.Move
import all GIE.Lift.Sequence
import all GIE.Lift.Stage
import all GIE.Lift.Cells
import all GIE.Lift.Matrix
import all GIE.Lift.Run
import all GIE.Integration.Expansion
import all GIE.Machine.Reserve
import all GIE.Machine.Relocate
import all GIE.Backend.Strings
import all GIE.Actions.Product
import all GIE.Actions.Encode
import all GIE.Actions.Action
import all GIE.Actions.Projection
import all GIE.Pasting.Incidence
import all GIE.Pasting.Entry
import all GIE.Pasting.Write
import all GIE.Pasting.Paid
import all GIE.Pasting.Box
import all GIE.Pasting.Data
import all GIE.Pasting.Matrix
import all GIE.Pasting.Link
import all GIE.Pasting.Trial
import all GIE.Pasting.Constraints
import all GIE.Pasting.Play
import all GIE.Boundary.Frame
import all GIE.Boundary.Restriction
import all GIE.Boundary.Projection
import all GIE.Boundary.Read
import all GIE.Boundary.Project
import all GIE.Boundary.Merge
import all GIE.Graphs.Padding
import all GIE.Labels.Port
import all GIE.Lists.Index
import all GIE.Lists.Matching
import all GIE.Lists.Read
import all GIE.Lists.Job
import all GIE.Lists.Run
import all GIE.Machine.Arrays
import all GIE.Pieces.Piece
import all GIE.Pieces.Cut
import all GIE.Pieces.Transport
import all GIE.Pieces.Patch
import all GIE.Pieces.Paste
import all GIE.Arrays.Choose
import all GIE.Arrays.Paths
import all GIE.Pieces.Fibers
import all GIE.Pieces.Label
import all GIE.Pieces.Reindex
import all GIE.Pieces.Directory
import all GIE.Pieces.Query
import all GIE.Pieces.Trials
import all GIE.Pieces.Known
import all GIE.Pieces.Child
import all GIE.Pieces.Names
import all GIE.Pieces.Select
import all GIE.Pieces.Inputs
import all GIE.Saturation.Rank
import all GIE.Saturation.Stable
import all GIE.Saturation.Algebra
import all GIE.Saturation.Invariant
import all GIE.Saturation.Class
import all GIE.Saturation.Palette
import all GIE.Saturation.Access
import all GIE.Saturation.Update
import all GIE.Saturation.Compute
import all GIE.Cores.Growth
import all GIE.Cores.Transfer
import all GIE.Cores.Compute
import all GIE.Cores.Scenes
import all GIE.Cores.Cover
import all GIE.Cores.Launch
import all GIE.Cores.Compare
import all GIE.Cores.Program
import all GIE.Trees.Layer
import all GIE.Trees.Tree
import all GIE.Trees.Drop
import all GIE.Trees.Read
import all GIE.Trees.Build
import all GIE.Trees.Pass
import all GIE.Trees.Choice
import all GIE.Trees.Find
import all GIE.Tables.State
import all GIE.Tables.Base
import all GIE.Tables.Trace
import all GIE.Tables.Root
import all GIE.Tables.Access
import all GIE.Tables.Advance
import all GIE.Tables.Decide
import all GIE.Search.Colors
import all GIE.Search.Pins
import all GIE.Search.Greedy
import all GIE.Search.Read
import all GIE.Search.Ask
import all GIE.Search.Rows
import all GIE.Search.Reply
import all GIE.Groups.Trials
import all GIE.Groups.Collect
import all GIE.Groups.Chain
import all GIE.Groups.Packet
import all GIE.Groups.Cross
import all GIE.Groups.Input
import all GIE.Groups.Parse
import all GIE.Integration.Adaptive
import all GIE.Integration.Structure
import all GIE.Example.Book
import all GIE.Example.Match
import all GIE.Example.Ends
import all GIE.Descent.Totals
import all GIE.Descent.Parents
import all GIE.Descent.Stamp
import all GIE.Descent.Indices
import all GIE.Descent.Local
import all GIE.Descent.Code
import all GIE.Descent.Packets
import all GIE.Descent.Step
import all GIE.Descent.Lookup
import all GIE.Descent.Visible
import all GIE.Descent.PacketRead
import all GIE.Descent.Program
import all GIE.Descent.Refine
import all GIE.Descent.State
import all GIE.Descent.Iterate
import all GIE.Descent.Storage
import all GIE.Descent.Transition
import all GIE.Descent.Loop
import all GIE.Descent.Batch
import all GIE.Descent.Combine
import all GIE.Integration.Descent
import all GIE.Layers.Choose
import all GIE.Layers.Read
import all GIE.Layers.Bridge
import all GIE.Layers.Retract
import all GIE.Layers.Change
import all GIE.Layers.Points
import all GIE.Layers.Write
import all GIE.Layers.Duplicate
import all GIE.Orbits.Orbit
import all GIE.Orbits.Read
import all GIE.Orbits.Test
import all GIE.Orbits.Select
import all GIE.Orbits.Pairs
import all GIE.Orbits.PairTest
import all GIE.Simple.Coordinates
import all GIE.Simple.Projection
import all GIE.Simple.Letters
import all GIE.Simple.Diagonals
import all GIE.Simple.Elements
import all GIE.Simple.Local
import all GIE.Simple.Orders
import all GIE.Simple.Natural
import all GIE.Factors.Input
import all GIE.Factors.Assembly
import all GIE.Factors.Rule
import all GIE.Factors.Cutoff
import all GIE.Factors.Small
import all GIE.Factors.Large
import all GIE.Factors.Implementation
import all GIE.Factors.Plan
import all GIE.Labels.Complete
import all GIE.Integration.Strict
import all GIE.Scalars.Levels
import all GIE.Scalars.Difference
import all GIE.Scalars.Orbit
import all GIE.Scalars.Eigen
import all GIE.Scalars.Indices
import all GIE.Scalars.Sylow
import all GIE.Positions.Characters
import all GIE.Positions.Elementary
import all GIE.Positions.Index
import all GIE.Positions.Numbers
import all GIE.Positions.Plain
import all GIE.Positions.Direction
import all GIE.Positions.Select
import all GIE.Positions.Combine
import all GIE.Positions.Tensor
import all GIE.Positions.Operator
import all GIE.Positions.Packing
import all GIE.Positions.Budget
import all GIE.Positions.Bound
import all GIE.Scalars.Origin
import all GIE.Scalars.Image
import all GIE.Positions.Row
import all GIE.Directions.Entries
import all GIE.Directions.Corner
import all GIE.Directions.Slot
import all GIE.Directions.Component
import all GIE.Directions.Product
import all GIE.Directions.Read
import all GIE.Directions.Move
import all GIE.Directions.Deck
import all GIE.Directions.Visit
import all GIE.Directions.Planes
import all GIE.Directions.Write
import all GIE.Affine.Factor
import all GIE.Affine.Translation
import all GIE.Affine.Input
import all GIE.Affine.Images
import all GIE.Affine.Plan
import all GIE.Integration.Sharp
import all GIE.Flow.Tight
import all GIE.Flow.Obstacle
import all GIE.Flow.Matching
import all GIE.Flow.Paths
import all GIE.Flow.Spread
import all GIE.Flow.Loss
import all GIE.Flow.Band
import all GIE.Flow.Transfer
import all GIE.Packing.Assembly
import all GIE.Packing.Stem
import all GIE.Packing.Classes
import all GIE.Packing.Branch
import all GIE.Packing.Split
import all GIE.Packing.Forest
import all GIE.Packing.Clique
import all GIE.Packing.Partition
import all GIE.Packing.Domain
import all GIE.Packing.Boundary
import all GIE.Packing.Stable
import all GIE.Structure.Boundary
import all GIE.Density.Edges
import all GIE.Density.Arithmetic
import all GIE.Density.Deletion
import all GIE.Density.Cohesion
import all GIE.Density.Linkage
import all GIE.Density.Fork
import all GIE.Density.Bags
import all GIE.Density.Merge
import all GIE.Density.Cost
import all GIE.Density.Reduced
import all GIE.Density.Thick
import all GIE.Routes.Charges
import all GIE.Routes.Line
import all GIE.Routes.Family
import all GIE.Routes.Occupied
import all GIE.Routes.FreeEnd
import all GIE.Routes.Redirect
import all GIE.Routes.Clean
import all GIE.Routes.Initial
import all GIE.Routes.Select
import all GIE.Routes.Tubes
import all GIE.Routes.Middle
import all GIE.Routes.Subdivision
import all GIE.Drawing.Trace
import all GIE.Drawing.Lift
import all GIE.Drawing.Bound
import all GIE.Packing.Chain
import all GIE.Packing.Integrity
import all GIE.Seeds.Setup
import all GIE.Seeds.Blocks
import all GIE.Seeds.Cells
import all GIE.Seeds.Region
import all GIE.Seeds.Maximal
import all GIE.Seeds.Walk
import all GIE.Seeds.Leg
import all GIE.Seeds.Roles
import all GIE.Flow.Complete
import all GIE.Drawing.Arms
import all GIE.Seeds.Gates
import all GIE.Seeds.Layers
import all GIE.Seeds.Zone
import all GIE.Seeds.Reserve
import all GIE.Seeds.Fans
import all GIE.Seeds.Capacity
import all GIE.Seeds.Hinge
import all GIE.Seeds.Requests
import all GIE.Seeds.Optimal
import all GIE.Seeds.Routing
import all GIE.Seeds.Drawing
import all GIE.Counting.Coordinates
import all GIE.Counting.Uniform
import all GIE.Integration.Main
import all GIE.Labels.Compare
import all GIE.Labels.Program
import all GIE.Machine.RecordsFilter
import all GIE.Model.Short
import all GIE.Seeds.Collisions
import all GIE.Seeds.Escape
import all GIE.Seeds.Marginals
import all GIE.Seeds.Orbits
import all GIE.Seeds.Reject
import all GIE.Seeds.Triangles
import all GIE.Structure.Seed
import all GIE.Integration.Classification
import all GIE.Model.Literal
import all Equivalence.Classification
import all Equivalence.Coverage
import all Equivalence.Families
import Lean

/-! # Public contracts and transitive assumptions checked in one place -/

/- Graph promise, serialization, output recovery and cost model. -/
#print GIE.CliqueSubdivision
#print GIE.ExcludesCliqueSubdivision
#print GIE.PairEncoding
#print GIE.encodePair
#print GIE.reply
#print GIE.Correct
#print GI.GeneratesAut
#print GIE.FullCorrect
#print GIE.FullAnswers
#print GI.RAM.Program
#print GI.RAM.Op.cost
#print GI.RAM.step
#print GI.RAM.run
#print GI.RAM.RunsIn
#print GI.LogSquaredBudget
#print GIE.FullBound
#print GIE.UniformExclusion
#print GIE.Literal
#check GIE.literal_iff
#check GIE.full_cosets
#check GIE.FullBound.short
#check GIE.FullBound.total

/- The paid programs and the two graph-theoretic inputs supplied internally. -/
#check GIE.explicit_of_cfsg
#print GIE.Labels.BoundarySolver
#print GIE.CoprimeBound
#print GIE.SubsetBound
#print GIE.RecordBound
#print GIE.ListBound
#print GIE.Trees.BoundaryBound
#print GIE.Trees.SeedClass
#print GIE.Structure.width
#check GIE.boundary_estimate
#check GIE.seed_estimate

/- Input choices and vertex-group specification for the hypergraph consequence. -/
#print GIE.Hypergraph.BoundOn
#print GIE.Hypergraph.Bound
#print GIE.Hypergraph.MatrixBound
#print GIE.Hypergraph.Side.matrix
#check GIE.Hypergraph.row_bits
#print GIE.Hypergraph.Correct
#print GIE.Hypergraph.Generates
#print GIE.Hypergraph.Isomorphism
#print GIE.Hypergraph.price

/- Classification is first a hypothesis, then a separate theorem application. -/
#print GI.CFSG
#check GIE.exclusion_of_cfsg
#check GIE.hypergraph_of_cfsg
#check GIE.incidence_of_cfsg
#check GI.Equivalence.axiomMath
#check GI.Equivalence.classification
#check GIE.exclusion
#check GIE.exclusion_checked
#check GIE.hypergraph
#check GIE.incidence

example : GI.CFSG → GIE.UniformExclusion := GIE.exclusion_of_cfsg
example : GI.CFSG := GI.Equivalence.classification
example : GIE.UniformExclusion := GIE.exclusion
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.FullBound p a c ∧ GIE.Literal p a c :=
  GIE.exclusion_checked
example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.Hypergraph.Bound p a c :=
  GIE.hypergraph

example : ∃ (p : GI.RAM.Program) (a c : ℕ), GIE.Hypergraph.MatrixBound p a c :=
  GIE.incidence

open Lean in
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let auditNames := [
    ``GIE.exists_encoding,
    ``GIE.reordered,
    ``GIE.PairEncoding.orders,
    ``GIE.PairEncoding.unique,
    ``GIE.PairEncoding.length_ge,
    ``GIE.PairEncoding.length_le,
    ``GIE.no_suffix,
    ``GIE.fullAnswers_iff,
    ``GIE.fullAnswers_self,
    ``GIE.reply_unequal,
    ``GIE.exact_witness,
    ``GIE.full_cosets,
    ``GIE.ExcludesCliqueSubdivision.of_injective,
    ``GIE.ExcludesCliqueSubdivision.induce,
    ``GIE.at_actual_order,
    ``GIE.FullBound.total,
    ``GIE.FullBound.execution,
    ``GIE.Backend.call_iff,
    ``GIE.Backend.price,
    ``GIE.Backend.wire_orientation,
    ``GIE.Backend.FourPoints.denominator_strict,
    ``GIE.Backend.FourPoints.kernel_all,
    ``GIE.Backend.three_points,
    ``GIE.providers_of_cfsg,
    ``GIE.explicit_of_cfsg,
    ``GIE.Threshold.boundary_budget,
    ``GIE.Labels.key_test,
    ``GIE.Labels.two_sided_test,
    ``GIE.Labels.Correct.full,
    ``GIE.Labels.differences,
    ``GIE.Labels.Correct.output_length,
    ``GIE.Labels.forward_move,
    ``GIE.Labels.forward_self,
    ``GIE.Labels.decode_witness,
    ``GIE.Labels.forward_cycle,
    ``GIE.Labels.distinct_orders,
    ``GIE.Labels.count_candidates,
    ``GIE.Labels.solve_correct,
    ``GIE.Labels.solve_empty,
    ``GIE.Labels.solve_small,
    ``GIE.Wire.records_length,
    ``GIE.Wire.partial_width,
    ``GIE.Machine.iterate,
    ``GIE.Labels.Expansion.implementation,
    ``GIE.Machine.factorial_price,
    ``GIE.Labels.factorial_service,
    ``GIE.Labels.factorial_solver,
    ``GIE.Transport.support_bound,
    ``GIE.Transport.detect,
    ``GIE.Transport.gram_iff,
    ``GIE.Transport.Covers.square,
    ``GIE.Transport.final_test,
    ``GIE.Transport.integral_project,
    ``GIE.Transport.integer_certificate,
    ``GIE.Transport.certificate_mod,
    ``GIE.Transport.large_prime,
    ``GIE.Transport.common_prime,
    ``GIE.Transport.characteristic_safe,
    ``GIE.Transport.compact_spans,
    ``GIE.Transport.compact_test,
    ``GIE.Transport.compact_size,
    ``GIE.Transport.safe_levels,
    ``GIE.Transport.advance,
    ``GIE.Transport.passes_move,
    ``GIE.Transport.Chart.mul,
    ``GIE.Transport.Round.exact,
    ``GIE.Transport.Round.dimension,
    ``GIE.Transport.pair_exact,
    ``GIE.Fiber.place_exact,
    ``GIE.Acting.coprime,
    ``GIE.Space.dimension,
    ``GIE.Transport.chooseSieve,
    ``GIE.Transport.transport_exact,
    ``GIE.Slots.scalar_bound,
    ``GIE.Slots.field_size,
    ``GIE.Slots.Roots.classicalFamily,
    ``GIE.Slots.simple_index,
    ``GIE.Slots.projective_index,
    ``GIE.Slots.slot_index,
    ``GIE.Slots.slots,
    ``GIE.backends,
    ``GIE.Machine.Routine.branch,
    ``GIE.Machine.Routine.loop,
    ``GIE.Machine.Routine.collect,
    ``GIE.Machine.Routine.vector,
    ``GIE.Acting.receive_correct,
    ``GIE.Backend.Tables.array,
    ``GIE.Cells.shift_answers,
    ``GIE.Induced.exact,
    ``GIE.Vectors.Simple.grid_exact,
    ``GIE.Vectors.Simple.routine,
    ``GIE.Vectors.stable_of_le,
    ``GIE.Vectors.nonzero_map,
    ``GIE.Vectors.arrows_iff,
    ``GIE.Vectors.candidate_span,
    ``GIE.Vectors.Chosen.exists_live,
    ``GIE.Vectors.Query.Screen.obtainRows,
    ``GIE.Vectors.Query.Screen.drops,
    ``GIE.Vectors.Query.invariant,
    ``GIE.Vectors.Query.tests,
    ``GIE.Backend.Tables.simultaneous,
    ``GIE.Vectors.Query.Read.stage,
    ``GIE.Vectors.Query.slot,
    ``GIE.Vectors.Query.routine,
    ``GIE.coprime_of_cfsg,
    ``GIE.Columns.choose,
    ``GIE.Columns.trimmed,
    ``GIE.Columns.find_prime,
    ``GIE.Columns.shift_entry,
    ``GIE.Columns.pair_word,
    ``GIE.Columns.pair_image,
    ``GIE.Columns.write_query,
    ``GIE.Columns.fourth_word,
    ``GIE.Columns.tensor_image,
    ``GIE.Machine.Routine.started,
    ``GIE.second_table,
    ``GIE.Subsets.Read.start,
    ``GIE.Subsets.Active.query,
    ``GIE.Subsets.live_program,
    ``GIE.Subsets.Request.bounded,
    ``GIE.Subsets.routine,
    ``GIE.subsets_service,
    ``GIE.subsets_of_cfsg,
    ``GIE.Wire.Records.dedup,
    ``GIE.Records.blocks_push,
    ``GIE.Records.Weighted.same_graph,
    ``GIE.Records.pack_equiv,
    ``GIE.Records.support_word,
    ``GIE.Records.Rows.correct,
    ``GIE.Records.Rows.routine,
    ``GIE.Records.Weighted.recode,
    ``GIE.Nested.necessary,
    ``GIE.Nested.compare,
    ``GIE.Nested.Live.exact,
    ``GIE.Nested.Active.second,
    ``GIE.Nested.routine,
    ``GIE.Records.Rows.Coset.exact,
    ``GIE.Records.Rows.Coset.routine,
    ``GIE.Tuples.injective,
    ``GIE.Tuples.exact,
    ``GIE.Tuples.Request.correct,
    ``GIE.Tuples.Request.Coset.exact,
    ``GIE.Tuples.Request.Coset.routine,
    ``GIE.records_of_cfsg,
    ``GIE.tuples_of_cfsg,
    ``GIE.Fiber.stabilizer,
    ``GIE.Fiber.witness,
    ``GIE.Hypergraph.spec,
    ``GIE.Hypergraph.correct,
    ``GIE.Hypergraph.program,
    ``GIE.Hypergraph.paid,
    ``GIE.Hypergraph.convert,
    ``GIE.hypergraph_of_cfsg,
    ``GIE.Closure.stable,
    ``GIE.Closure.least,
    ``GIE.Closure.cl_mono,
    ``GIE.Closure.idempotent,
    ``GIE.Closure.equivariant,
    ``GIE.Closure.histogram,
    ``GIE.Closure.ordinary_counts,
    ``GIE.Closure.execute,
    ``GIE.Closure.ordinary_mask,
    ``GIE.Closure.paired_mask,
    ``GIE.Occurrences.cover_small,
    ``GIE.Occurrences.Family.contained,
    ``GIE.Occurrences.Family.complete,
    ``GIE.Candidate.compress_eq,
    ``GIE.Lift.Scene.signature_equal,
    ``GIE.Lift.Batch.cover,
    ``GIE.Lift.Expansion.complete,
    ``GIE.Lift.Expansion.routine,
    ``GIE.expansion_service,
    ``GIE.closure_of_cfsg,
    ``GIE.Machine.Reserve.continuation,
    ``GIE.Machine.Reserve.charge,
    ``GIE.Machine.Routine.reserve,
    ``GIE.Backend.Tables.strings,
    ``GIE.Pasting.Entry.correct,
    ``GIE.Pasting.Box.routine,
    ``GIE.Pasting.Trial.sound,
    ``GIE.Pasting.Trial.complete,
    ``GIE.Pasting.Trial.short,
    ``GIE.Pasting.Trial.routine,
    ``GIE.Boundary.agree,
    ``GIE.Boundary.adjust,
    ``GIE.Boundary.Shows.unique,
    ``GIE.Boundary.Shows.mul,
    ``GIE.Boundary.Shows.symm,
    ``GIE.Boundary.Shows.one,
    ``GIE.Boundary.restriction,
    ``GIE.Boundary.Projection.exact,
    ``GIE.Boundary.Image.exact,
    ``GIE.Boundary.Image.word,
    ``GIE.Boundary.compact_short,
    ``GIE.Boundary.unite_exact,
    ``GIE.Boundary.unite_word,
    ``GIE.Threshold.slow_limit,
    ``GIE.Labels.enumeration_exact,
    ``GIE.Labels.paid_port,
    ``GIE.Lists.Index.Law.matches,
    ``GIE.Lists.Index.Visible.batch_word,
    ``GIE.Lists.Job.accepts,
    ``GIE.Lists.Job.routine,
    ``GIE.Machine.Routine.view,
    ``GIE.Machine.Routine.grid,
    ``GIE.Pieces.Piece.closed,
    ``GIE.Pieces.Piece.maps_mul,
    ``GIE.Pieces.Piece.maps_inv,
    ``GIE.Pieces.Cut.tag_eq,
    ``GIE.Pieces.Cut.Transport.permute,
    ``GIE.Pieces.Cut.Patch.paste,
    ``GIE.Arrays.path_iff,
    ``GIE.Arrays.Board.paths,
    ``GIE.Arrays.Truth.word,
    ``GIE.Pieces.Cut.together,
    ``GIE.Pieces.Cut.patch,
    ``GIE.Pieces.Cut.Related.eq,
    ``GIE.Pieces.Cut.related,
    ``GIE.Pieces.Cut.Transport.same,
    ``GIE.Pieces.Cut.base_of_rows,
    ``GIE.Pieces.Cut.Directory.exact,
    ``GIE.Pieces.Query.match_cell,
    ``GIE.Pieces.Query.covered,
    ``GIE.Pieces.Query.sound,
    ``GIE.Pieces.Query.complete,
    ``GIE.Pieces.Query.exact,
    ``GIE.Pieces.Query.short,
    ``GIE.Pieces.Cut.Known.child,
    ``GIE.Pieces.Cut.Known.labels,
    ``GIE.Pieces.Query.trial,
    ``GIE.Pieces.Query.routine,
    ``GIE.Saturation.exact,
    ``GIE.Saturation.bound,
    ``GIE.Saturation.uniform,
    ``GIE.Saturation.coherent,
    ``GIE.Saturation.moved,
    ``GIE.Saturation.pick_exists,
    ``GIE.Saturation.controlled,
    ``GIE.Saturation.invariant,
    ``GIE.Saturation.table_bound,
    ``GIE.Saturation.reach_board,
    ``GIE.Saturation.update,
    ``GIE.Saturation.compute,
    ``GIE.Saturation.selected_mask,
    ``GIE.Cores.last,
    ``GIE.Cores.small_prior,
    ``GIE.Cores.empty,
    ``GIE.Cores.full,
    ``GIE.Cores.prior_map,
    ``GIE.Cores.core_map,
    ``GIE.Cores.core_known,
    ``GIE.Cores.anchor,
    ``GIE.Cores.Test.covers,
    ``GIE.Cores.Test.short,
    ``GIE.Cores.Test.routine,
    ``GIE.Cores.Compare.cover,
    ``GIE.Cores.Compare.short,
    ``GIE.Cores.Compare.exact,
    ``GIE.Cores.Compare.routine,
    ``GIE.Trees.Layer.keep,
    ``GIE.Trees.Ink.at_child,
    ``GIE.Trees.Ink.pass,
    ``GIE.Trees.structural,
    ``GIE.Trees.large,
    ``GIE.Trees.Ink.Known.test,
    ``GIE.Trees.PairInput.bounded,
    ``GIE.Trees.PairInput.linear,
    ``GIE.Trees.Round.choose,
    ``GIE.Tables.Solved.law,
    ``GIE.Tables.Solved.lower,
    ``GIE.Tables.child,
    ``GIE.Tables.unit_cell,
    ``GIE.Tables.next_data,
    ``GIE.Tables.root_hit,
    ``GIE.Tables.advance,
    ``GIE.Tables.length,
    ``GIE.Tables.table,
    ``GIE.Tables.decide_pair,
    ``GIE.Search.pass_color,
    ``GIE.Search.forced,
    ``GIE.Search.tested,
    ``GIE.Search.continues,
    ``GIE.Search.forcedRows_hit,
    ``GIE.Search.image,
    ``GIE.Search.answer_spec,
    ``GIE.Search.Ask.check,
    ``GIE.Search.Ask.build,
    ``GIE.Search.Ask.solve,
    ``GIE.Groups.cross,
    ``GIE.Groups.Side.exact,
    ``GIE.Groups.Side.full,
    ``GIE.Groups.Side.group,
    ``GIE.Groups.Packet.valid,
    ``GIE.Groups.Packet.correct,
    ``GIE.Groups.Packet.compare,
    ``GIE.Groups.Packet.run,
    ``GIE.Groups.Input.least,
    ``GIE.Groups.Input.linear,
    ``GIE.Groups.Input.width,
    ``GIE.Groups.Input.valid,
    ``GIE.Groups.split_rows,
    ``GIE.Groups.read_edges,
    ``GIE.Groups.Input.program,
    ``GIE.word_size,
    ``GIE.adaptive_of_cfsg,
    ``GIE.first_adaptive,
    ``GIE.Adaptive.apply,
    ``GIE.first_exclusion,
    ``GIE.sharp_exclusion,
    ``GIE.Example.degrees,
    ``GIE.Example.number,
    ``GIE.Example.make_surj,
    ``GIE.Example.count,
    ``GIE.Example.opening,
    ``GIE.Descent.by_parts,
    ``GIE.Descent.rekey,
    ``GIE.Descent.Carries.up,
    ``GIE.Descent.Carries.present,
    ``GIE.Descent.Stamp.same,
    ``GIE.Descent.send_mul,
    ``GIE.Descent.delta_mul,
    ``GIE.Descent.Stamp.correct,
    ``GIE.Descent.Stamp.equivariant,
    ``GIE.Descent.Stamp.step,
    ``GIE.Descent.Step.correct,
    ``GIE.Descent.Step.next_spec,
    ``GIE.Descent.Step.program,
    ``GIE.Descent.Step.run,
    ``GIE.Descent.Node.finished,
    ``GIE.Descent.Node.increase,
    ``GIE.Descent.Task.terminal,
    ``GIE.Descent.Node.size,
    ``GIE.Descent.Turn.run,
    ``GIE.Descent.Task.run,
    ``GIE.Descent.batch_iff,
    ``GIE.Descent.intersection,
    ``GIE.Descent.correct,
    ``GIE.Descent.execute,
    ``GIE.port_of_provider,
    ``GIE.list_of_provider,
    ``GIE.adaptive_of_provider,
    ``GIE.exclusion_of_provider,
    ``GIE.Descent.Gap.incomplete,
    ``GIE.Descent.Gap.supplement,
    ``GIE.Descent.Gap.chief,
    ``GIE.Descent.Gap.Given.selected,
    ``GIE.Descent.Gap.Given.comm_bit,
    ``GIE.Descent.Gap.comm_split,
    ``GIE.Descent.Gap.retract_left,
    ``GIE.Descent.Gap.retract_right,
    ``GIE.Descent.Gap.Given.change,
    ``GIE.Descent.Gap.Given.retract,
    ``GIE.Descent.Gap.provider,
    ``GIE.Descent.Gap.points_fixed,
    ``GIE.Descent.Gap.Detector.build,
    ``GIE.Descent.Gap.Probe.fixed,
    ``GIE.Descent.Gap.Probe.complete,
    ``GIE.Descent.Gap.Probe.Visible.shown,
    ``GIE.Descent.Gap.Probe.Visible.test,
    ``GIE.Descent.Gap.Trials.run,
    ``GIE.Descent.Gap.Detector.matched,
    ``GIE.Descent.Gap.Presented.finish,
    ``GIE.Descent.Gap.overlap_normal,
    ``GIE.Descent.Gap.Chart.separate,
    ``GIE.Descent.Gap.Chart.detects,
    ``GIE.Descent.Gap.Chart.kills,
    ``GIE.Descent.Gap.Chart.independent,
    ``GIE.Descent.Gap.Chart.element_split,
    ``GIE.Descent.Gap.Chart.order_small,
    ``GIE.Descent.Gap.Chart.order_present,
    ``GIE.Descent.Gap.Chart.natural_split,
    ``GIE.Descent.Gap.fromPiece,
    ``GIE.Descent.Gap.member,
    ``GIE.Descent.Gap.assemble,
    ``GIE.Descent.Gap.realizes,
    ``GIE.Descent.Gap.small_case,
    ``GIE.Descent.Gap.Large.complete,
    ``GIE.Descent.Gap.Large.visible,
    ``GIE.Descent.Gap.Large.solve,
    ``GIE.Descent.Gap.product_plan,
    ``GIE.Descent.Gap.nonabelian_plan,
    ``GIE.Labels.Port.full_correct,
    ``GIE.Labels.Port.run_full,
    ``GIE.boundary_of_provider,
    ``GIE.strict_of_abelian,
    ``GIE.Scalars.exhaust,
    ``GIE.Scalars.vanish,
    ``GIE.Scalars.Record.period_bound,
    ``GIE.Scalars.pair_period,
    ``GIE.Scalars.scalar,
    ``GIE.Positions.character_count,
    ``GIE.Positions.stationary,
    ``GIE.Positions.elementary,
    ``GIE.Positions.rotation_bound,
    ``GIE.Positions.Choice.cost,
    ``GIE.Positions.Choice.proportional,
    ``GIE.Positions.plain,
    ``GIE.Positions.local_group,
    ``GIE.Positions.turn,
    ``GIE.Positions.still,
    ``GIE.Positions.tensor_ne,
    ``GIE.Positions.tensor_scale,
    ``GIE.Positions.tensor_partial,
    ``GIE.Positions.realized,
    ``GIE.Positions.operator_ne,
    ``GIE.Positions.scales,
    ``GIE.Positions.parts,
    ``GIE.Positions.rest,
    ``GIE.Positions.total,
    ``GIE.Positions.bound,
    ``GIE.Scalars.period_on_origin,
    ``GIE.Scalars.index_exact,
    ``GIE.Positions.live,
    ``GIE.Positions.hits,
    ``GIE.Positions.stabilizes,
    ``GIE.Directions.entries,
    ``GIE.Directions.corner,
    ``GIE.Directions.answer,
    ``GIE.Directions.embedded,
    ``GIE.Directions.table,
    ``GIE.Directions.product,
    ``GIE.Directions.index_num,
    ``GIE.Directions.seed_eval,
    ``GIE.Directions.moved,
    ``GIE.Directions.equal,
    ``GIE.Directions.fits,
    ``GIE.Directions.Deck.covers,
    ``GIE.Directions.Deck.injective,
    ``GIE.Directions.Deck.at_step,
    ``GIE.Directions.Known.representatives,
    ``GIE.Directions.Known.step,
    ``GIE.Directions.Known.value,
    ``GIE.Directions.Deck.direct,
    ``GIE.Directions.Deck.fixed,
    ``GIE.Directions.Deck.shifted,
    ``GIE.Directions.Known.table,
    ``GIE.Descent.Gap.elementary_simple,
    ``GIE.Descent.Gap.degree_limit,
    ``GIE.Descent.Gap.dimension_limit,
    ``GIE.Descent.Gap.shift_trivial,
    ``GIE.Descent.Gap.shift_upper,
    ``GIE.Descent.Gap.shift_surjective,
    ``GIE.Descent.Gap.elementary_data,
    ``GIE.Descent.Gap.board_data,
    ``GIE.Descent.Gap.translate_table,
    ``GIE.Descent.Gap.affine_images,
    ``GIE.Descent.Gap.affine_shown,
    ``GIE.Descent.Gap.abelian_plan,
    ``GIE.descent_of_cfsg,
    ``GIE.list_of_cfsg,
    ``GIE.boundary_of_cfsg,
    ``GIE.adaptive_sharp,
    ``GIE.exclusion_of_estimates,
    ``GIE.Flow.Link.together,
    ``GIE.Flow.Link.separate,
    ``GIE.Flow.Link.barrier,
    ``GIE.Flow.Link.matching,
    ``GIE.Flow.Matching.separate,
    ``GIE.Flow.Matching.arrives,
    ``GIE.Flow.Matching.inside,
    ``GIE.Flow.spread,
    ``GIE.Flow.Band.propagate,
    ``GIE.Flow.Flexible.extend,
    ``GIE.Flow.Flexible.prepend,
    ``GIE.Packing.Scheme.join,
    ``GIE.Packing.Scheme.stem,
    ``GIE.Packing.forest,
    ``GIE.Packing.pack,
    ``GIE.Packing.subdivision,
    ``GIE.Packing.forbidden,
    ``GIE.Packing.Partition.network,
    ``GIE.Packing.Partition.boundary,
    ``GIE.Structure.boundary,
    ``GIE.Density.obtain_minimal,
    ``GIE.Density.Minimal.cohesive,
    ``GIE.Density.Cohesive.link,
    ``GIE.Density.Minimal.fork,
    ``GIE.Density.merge_cost,
    ``GIE.Density.reduce,
    ``GIE.Density.many,
    ``GIE.Density.dense_bags,
    ``GIE.Routes.Optimal.associate,
    ``GIE.Routes.Optimal.many,
    ``GIE.Routes.initial,
    ``GIE.Routes.rows,
    ``GIE.Routes.middle,
    ``GIE.Routes.Middle.apart,
    ``GIE.Routes.realize,
    ``GIE.Routes.force,
    ``GIE.Routes.sparse,
    ``GIE.Drawing.Diagram.lift,
    ``GIE.Drawing.Diagram.bound,
    ``GIE.Packing.Network.chain,
    ``GIE.Packing.Partition.intact,
    ``GIE.Seeds.Setup.identify,
    ``GIE.Seeds.Setup.fiber_large,
    ``GIE.Seeds.Setup.Component.full,
    ``GIE.Seeds.Setup.central,
    ``GIE.Seeds.Setup.shortest,
    ``GIE.Seeds.Setup.Leg.unique,
    ``GIE.Seeds.Setup.cross.small,
    ``GIE.Flow.Band.prepend,
    ``GIE.Flow.Band.denials,
    ``GIE.Flow.Band.full,
    ``GIE.Drawing.arms,
    ``GIE.Drawing.Arm.join,
    ``GIE.Seeds.Setup.apart,
    ``GIE.Seeds.Setup.Minimum.gates,
    ``GIE.Seeds.Setup.Leg.band,
    ``GIE.Seeds.Setup.Leg.local_loss,
    ``GIE.Seeds.reserves,
    ``GIE.Seeds.Setup.Leg.capacity,
    ``GIE.Seeds.Setup.hinge,
    ``GIE.Seeds.Setup.Hinge.incident,
    ``GIE.Seeds.Setup.Plan.sum,
    ``GIE.Seeds.Setup.Plan.extend,
    ``GIE.Seeds.Setup.maximal,
    ``GIE.Seeds.Setup.Routing.diagram,
    ``GIE.Seeds.Setup.Plan.bound,
    ``GIE.Counting.Uniform.lift,
    ``GIE.Counting.rare_escape,
    ``GIE.Counting.recover,
    ``GIE.Seeds.Setup.Leg.rare,
    ``GIE.Seeds.Setup.Plan.collisions,
    ``GIE.Seeds.Setup.projection,
    ``GIE.Seeds.Setup.endpoints,
    ``GIE.Seeds.Setup.startPivot,
    ``GIE.Seeds.Setup.endPivot,
    ``GIE.Seeds.Setup.Hinge.escape,
    ``GIE.Seeds.Setup.impossible,
    ``GIE.Structure.seed_class,
    ``GIE.Structure.wide,
    ``GIE.Structure.seed_width,
    ``GIE.boundary_estimate,
    ``GIE.seed_estimate,
    ``GIE.first_of_cfsg,
    ``GIE.FullBound.short,
    ``GIE.short_budget,
    ``GIE.exclusion_of_cfsg,
    ``GIE.exclusion,
    ``GIE.exclusion_checked,
    ``GIE.hypergraph,
    ``GIE.Hypergraph.row_bits,
    ``GIE.Hypergraph.decodeRow,
    ``GIE.Hypergraph.decodeRows,
    ``GIE.Hypergraph.readMatrix,
    ``GIE.Hypergraph.readIncidence,
    ``GIE.Hypergraph.matrix_size,
    ``GIE.Hypergraph.matrix_paid,
    ``GIE.Hypergraph.incidence_paid,
    ``GIE.Hypergraph.export_program,
    ``GIE.incidence_of_cfsg,
    ``GIE.incidence,
    ``GIE.literal_iff,
    ``GI.Equivalence.catalog,
    ``GI.Equivalence.exceptional,
    ``GI.Equivalence.listed_of_catalog,
    ``GI.Equivalence.of_classification,
    ``GI.Equivalence.axiomMath,
    ``GI.Equivalence.classification]
  let env ← getEnv
  let checks : List (Name × List Name) := [
    (``GI.Equivalence.catalog,
      [`CFSG.RankThree.PartOne.TCB.catalogBridgeFor_all]),
    (``GI.Equivalence.exceptional,
      [``GI.Equivalence.split, ``GI.Equivalence.twisted, ``GI.Equivalence.suzuki,
       ``GI.Equivalence.Ree.small, ``GI.Equivalence.Ree.large, ``GI.Equivalence.Ree.tits]),
    (``GI.Equivalence.listed_of_catalog,
      [``GI.Equivalence.classical, ``GI.Equivalence.exceptional, ``GI.Equivalence.sporadic]),
    (``GI.Equivalence.of_classification,
      [``GI.Equivalence.catalog, ``GI.Equivalence.listed_of_catalog]),
    (``GI.Equivalence.axiomMath,
      [`CFSG.Certified.classification_finite_simple_groups]),
    (``GI.Equivalence.classification,
      [``GI.Equivalence.of_classification, ``GI.Equivalence.axiomMath]),
    (``GIE.exclusion_of_cfsg,
      [``GIE.exclusion_of_estimates, ``GIE.boundary_estimate, ``GIE.seed_estimate]),
    (``GIE.exclusion,
      [``GIE.exclusion_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.exclusion_checked,
      [``GIE.exclusion, ``GIE.literal_iff]),
    (``GIE.incidence_of_cfsg,
      [``GIE.Hypergraph.export_program, ``GIE.Hypergraph.readIncidence,
       ``GIE.Hypergraph.incidence_paid]),
    (``GIE.incidence,
      [``GIE.incidence_of_cfsg, ``GI.Equivalence.classification]),
    (``GIE.hypergraph,
      [``GIE.hypergraph_of_cfsg, ``GI.Equivalence.classification])]
  unless auditNames.eraseDups.length == auditNames.length do
    throwError "Duplicate theorem in the global audit"
  for (root, required) in checks do
    unless auditNames.contains root do
      throwError "Proof dependency check outside the global audit: {root}"
    let some (.thmInfo info) := env.find? root
      | throwError "Expected a theorem at {root}"
    let used := info.value.getUsedConstants
    for dep in required do
      unless used.contains dep do
        throwError "Missing direct proof dependency {root} -> {dep}"
      logInfo m!"Proof dependency {root} -> {dep}"
  for root in auditNames do
    let some (.thmInfo _) := (← getEnv).find? root
      | throwError "Expected a theorem at {root}"
    let axs ← collectAxioms root
    for ax in axs do
      unless allowed.contains ax do
        throwError "Unexpected assumption {ax} in {root}"
    logInfo m!"{root} depends on axioms {axs.toList}"
  logInfo m!"Checked {auditNames.length} theorem roots."

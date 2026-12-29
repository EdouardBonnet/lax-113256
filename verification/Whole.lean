import Link
import Lax113256Proofs
import Lax641446Proofs
import Lax920634Proofs.Algorithm
import Lax920634Proofs.Results

/-!
Join the two local Lax submissions and the 6 statements used from the
expander library pinned in proofs/lakefile.toml. Check each conclusion
at its original type and fail if any nonstandard axiom survives.
-/
open Lean
set_option maxHeartbeats 0
set_option Elab.async false

run_cmd Lean.Elab.Command.liftCoreM do
  CheckClosure.check
    ["build-output.json", "../uniform-sparsest-cut-hardness/build-output.json"]
    [(`Lax920634.PolynomialConstruction.polynomial_time, `Lax920634Proofs.Algorithm.polynomial_time),
     (`Lax920634.ConstructionSize.size_bounds, `Lax920634Proofs.Results.ConstructionSize_size_bounds),
     (`Lax920634.ExpansionTreewidth.order_le_treewidth, `Lax920634Proofs.Results.ExpansionTreewidth_order_le_treewidth),
     (`Lax920634.ExplicitExpansion.expansion, `Lax920634Proofs.Results.ExplicitExpansion_expansion),
     (`Lax920634.PathExpansion.replacement_expansion, `Lax920634Proofs.Results.PathExpansion_replacement_expansion),
     (`Lax920634.SeedCorrectness.table_good, `Lax920634Proofs.Results.SeedCorrectness_table_good)]
    [`Lax113256.WidthHardness.hardness, `Lax113256.LayoutHardness.hardness,
     `Lax641446.UniformHardness.hardness, `Lax641446.ReweightedInstances.reduction,
     `Lax641446.CompiledInstances.analytic_experiments]

#print axioms Assembled.Lax113256.WidthHardness.hardness
#print axioms Assembled.Lax113256.LayoutHardness.hardness
#print axioms Assembled.Lax641446.UniformHardness.hardness
#print axioms Assembled.Lax641446.ReweightedInstances.reduction
#print axioms Assembled.Lax641446.CompiledInstances.analytic_experiments

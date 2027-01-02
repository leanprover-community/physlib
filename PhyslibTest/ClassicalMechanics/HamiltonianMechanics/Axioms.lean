/-
Copyright (c) 2026 Marcello Sega. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcello Sega
-/
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.FlowVariationalEquation
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.HamiltonianVectorField
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.SymplecticVariationalEquation
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PhaseSpaceVolume
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.PoincareTheorem
import PhyslibAlpha.ClassicalMechanics.HamiltonianMechanics.LiouvilleTheorem
import Lean

/-!
# Hamiltonian mechanics axiom audit

Check the transitive axiom dependencies of every public declaration
introduced in the formalisation of Poincaré's and Liouville's theorems.

The permitted axioms are the three standard Lean axioms:
* `propext`: propositional extensionality;
* `Classical.choice`: classical choice;
* `Quot.sound`: soundness of quotient types.

The audit fails if a declaration is missing or depends on any other
axiom, including `sorryAx`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed : List Name :=
    [`propext, `Classical.choice, `Quot.sound]

  let declarations : List Name := [
    `ClassicalMechanics.hasDerivAt_spatial_fderiv,
    `ClassicalMechanics.hasDerivAt_spatial_jacobian,
    `ClassicalMechanics.canonicalHamiltonianMap,
    `ClassicalMechanics.canonicalHamiltonianMap_coordinates,
    `ClassicalMechanics.hamiltonianVectorField,
    `ClassicalMechanics.hamiltonianVectorField_coordinates,
    `ClassicalMechanics.hamiltonianHessian,
    `ClassicalMechanics.transpose_hamiltonianHessian,
    `ClassicalMechanics.hasFDerivAt_hamiltonianVectorField,
    `ClassicalMechanics.toMatrix_fderiv_hamiltonianVectorField,
    `ClassicalMechanics.transpose_J_mul_add_J_mul_eq_zero,
    `ClassicalMechanics.symplectic_of_hasDerivAt_mul,
    `ClassicalMechanics.symplectic_of_hamiltonian_variational_equation,
    `ClassicalMechanics.measure_image_eq_of_symplectic_fderivWithin,
    `ClassicalMechanics.symplectic_spatial_jacobian_of_hamiltonian_flow,
    `ClassicalMechanics.hamiltonian_flow_measure_image
  ]

  logInfo "Hamiltonian mechanics axiom audit"
  logInfo m!"Allowed axioms: {allowed}"
  logInfo m!"Declarations to check: {declarations.length}"

  let mut passed : Nat := 0
  let mut failed : Nat := 0

  for decl in declarations do
    if !env.contains decl then
      logError m!"FAIL: {decl}\n  Declaration not found"
      failed := failed + 1
    else
      let axioms ← Lean.collectAxioms decl
      let unexpected := axioms.filter (fun ax => !allowed.contains ax)

      if unexpected.isEmpty then
        logInfo m!"PASS: {decl}\n  Axioms: {axioms}"
        passed := passed + 1
      else
        logError m!"FAIL: {decl}\n  Unexpected axioms: {unexpected}"
        failed := failed + 1

  logInfo m!"Axiom audit summary:
  Passed: {passed}
  Failed: {failed}
  Total:  {declarations.length}"

  if failed > 0 then
    throwError "Hamiltonian mechanics axiom audit failed"
  else
    logInfo "All declarations passed the axiom audit."

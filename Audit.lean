module

import all Glasner.Aut
import all Katznelson.Defs
import all Katznelson.Slope
import all Katznelson.Character
import all Katznelson.Dynamics
import all Glasner.Hull
import all Katznelson.Primes
import all Katznelson.Characters
import all Katznelson.Quats
import all Katznelson.Ink
import all Katznelson.Resample
import all Katznelson.Central
import all Katznelson.Band
import all Katznelson.Fibre
import all Katznelson.Jury
import all Katznelson.Coins
import all Katznelson.Fresh
import all Katznelson.Deform
import all Katznelson.Pinch
import all Katznelson.Mixed
import all Katznelson.Surface
import all Katznelson.Angles
import all Katznelson.UnitVector
import all Katznelson.QuotientDescent
import all Katznelson.SphereReset
import all Katznelson.Arcs
import all Katznelson.Localization
import all Katznelson.Bridge
import all Katznelson.Extra
import all Katznelson.Growth
import all Katznelson.Sphere
import all Katznelson.Rotation
import all Katznelson.Pixels
import all Katznelson.Radial
import all Katznelson.Euclidean
import all Katznelson.Reducer
import all Katznelson.Blend
import all Katznelson.Bump
import all Katznelson.Phase
import all Katznelson.Light
import all Katznelson.Shifted
import all Katznelson.Layer
import all Katznelson.Pulse
import all Katznelson.Rows
import all Katznelson.Drift
import all Katznelson.Moves
import all Katznelson.Trace
import all Katznelson.Avoid
import all Katznelson.Survey
import all Katznelson.Visits
import all Katznelson.Dim
import all Katznelson.Score
import all Katznelson.Listing
import all Katznelson.Guide
import all Katznelson.Divide
import all Katznelson.Layers
import all Katznelson.Assembly
import all Katznelson.Raw
import all Katznelson.VecLift
import all Katznelson.Round
import all Katznelson.Greedy
import all Katznelson.Adjust
import all Katznelson.Axis
import all Katznelson.Steps
import all Katznelson.Board
import all Katznelson.ToCyclic
import all Katznelson.Meter
import all Katznelson.Moduli
import all Katznelson.Remainder
import all Katznelson.Ticks
import all Katznelson.Signal
import all Katznelson.Address
import all Katznelson.MeterMain
import all Katznelson.FiniteInput
import all Katznelson.GridSpan
import all Katznelson.Signed
import all Katznelson.Stretch
import all Katznelson.Wave
import all Glasner.Smooth
import all Glasner.Signal
import all Glasner.Clock
import all Glasner.Join
import all Glasner.Bridge
import all Glasner.Stages
import all Glasner.Bounds
import all Glasner.Compact
import all Glasner.Limit
import all Glasner.Convergence
import all Glasner.Result
import all Glasner
import all Palomar.Challenge
import all Palomar.Solution
import Lean.Util.CollectAxioms

open Lean Elab Command

/- Check the transitive kernel dependencies of the project declarations,
including private declarations exported through proof bodies. -/
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut checked : Nat := 0
  let mut privateChecked : Nat := 0
  for (name, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if let some modName := env.allImportedModuleNames[idx.toNat]? then
        if (`Glasner).isPrefixOf modName || (`Katznelson).isPrefixOf modName ||
            (`Palomar).isPrefixOf modName then
          let unexpected := (← collectAxioms name).filter fun axiomName ↦ !allowed.contains axiomName
          unless unexpected.isEmpty do
            throwError "Unexpected axioms of {name}: {unexpected}"
          checked := checked + 1
          if Lean.isPrivateName name then
            privateChecked := privateChecked + 1
  unless checked > 0 && privateChecked > 0 do
    throwError "Missing project declarations or private proof declarations"
  logInfo m!"Checked {checked} declarations, including {privateChecked} private names. Permitted axioms only."

#check Katznelson.Glasner.glasner
#print axioms Katznelson.Glasner.glasner
#print axioms Katznelson.Glasner.bridge
#print axioms Katznelson.FiniteRotation.finite_rotations
#print axioms Katznelson.finite_sphere

#print axioms Katznelson.Submission.solution

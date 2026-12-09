module

public meta import Lean.Elab.Command
import all GouldScalarRuns
import all KnuthGould
import all KnuthGould.Amplitude
import all KnuthGould.ArcGeometry
import all KnuthGould.ArcIntegral
import all KnuthGould.ArcLoss
import all KnuthGould.ArcNormalize
import all KnuthGould.BellReference
import all KnuthGould.Certificate
import all KnuthGould.Classical
import all KnuthGould.CoefficientPeak
import all KnuthGould.Contour
import all KnuthGould.CorrectedCrossings
import all KnuthGould.CorrectedScore
import all KnuthGould.DecayScale
import all KnuthGould.Defs
import all KnuthGould.Entire
import all KnuthGould.ExactCycles
import all KnuthGould.Flow
import all KnuthGould.Gaussian
import all KnuthGould.GaussianTail
import all KnuthGould.Growth
import all KnuthGould.Identification
import all KnuthGould.Integral
import all KnuthGould.Interlace
import all KnuthGould.LocalModel
import all KnuthGould.Localization
import all KnuthGould.MassRate
import all KnuthGould.MassScale
import all KnuthGould.Mixed
import all KnuthGould.ModelIdentity
import all KnuthGould.PeakLower
import all KnuthGould.PeakUpper
import all KnuthGould.PhaseDerivative
import all KnuthGould.PhaseTransfer
import all KnuthGould.PhaseVerdict
import all KnuthGould.PointMass
import all KnuthGould.PoissonMoment
import all KnuthGould.Positive
import all KnuthGould.RatioResidues
import all KnuthGould.Ratios
import all KnuthGould.Relocation
import all KnuthGould.RunTransfer
import all KnuthGould.RunTransferApplication
import all KnuthGould.SaddleGeometry
import all KnuthGould.SaddleWindow
import all KnuthGould.ScalarPeak
import all KnuthGould.Shape
import all KnuthGould.Sharp
import all KnuthGould.Sharpness
import all KnuthGould.SignedMass
import all KnuthGould.StirlingCoefficients
import all KnuthGould.UpperEstimate
import all KnuthGould.WindowAssembly
import all Palomar.Solution

/-! Check the axioms of all library and Solution declarations, including private ones. -/

open Lean Elab Command

elab "#audit_knuth_gould" : command => do
  let env ← getEnv
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let mut violations := #[]
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`KnuthGould).isPrefixOf m || m == `GouldScalarRuns || m == `Palomar.Solution then
      for name in data.constNames do
        let axioms ← liftCoreM <| collectAxioms name
        let unexpected := axioms.filter (!allowed.contains ·)
        if !unexpected.isEmpty then
          violations := violations.push (name, unexpected)
  unless violations.isEmpty do
    throwError m!"Unexpected axioms: {violations}"
  logInfo "Library and Solution declarations use only the permitted axioms."

#audit_knuth_gould

Multipliers and disjointness from light mixing
Sohail Farhangi (submitting contributor)
100% AI generated

LightMixing.lean is a single proof file of 69,944 lines. It imports only
external libraries. The Lean 4.36.0-rc1 toolchain and the Mathlib commit
3d14fd9a313ac35ed4b5c653ed5d99157c9e29f6 are pinned in this directory.

Run the following commands here.

    lake exe cache get
    lake build LightMixing
    lake env lean -DwarningAsError=true Audit.lean
    lake env leanchecker -v LightMixing

The checked file has SHA-256 digest
e2e182ec4b91766e1fd4140bd5b333e3aacdc11806e5fca144b603fd08161e39

Checked 8123 declarations, including 1311 private names. Permitted axioms only.

The table gives line numbers for the theorem declarations. Some of
the statements use several lemmas. The coverage guide in the modular
project explains the hypotheses and proof variants. The separate
challenge and solution aliases belong to the modular project.

  4858  Theorem A  Mixing.System.supportFactor_isSupportGenerated
  4925  Theorem A  Mixing.System.trivialSupport_iff_light
  4616  Theorem A  Mixing.IsFamilyJoining.isSupportGenerated
 36819  Theorem A  LightMixing.theoremA_duality
 36836  Theorem A  LightMixing.theoremA_inclusions
 60144  Theorem B  LightMixing.theoremB
 63381  Theorem B  LightMixing.theoremB_no_family_general
 36585  Theorem C  LightMixing.theoremC
 36555  Theorem C  LightMixing.theoremC_sharpness
 10739  Theorem 2.5  LightMixing.theorem2_5
  8106  Lemma 2.6  LightMixing.lemma2_6
  9424  Lemma 2.7  LightMixing.lemma2_7
 66895  Lemma 2.8  LightMixing.lemma2_8
 66719  Corollary 2.9  LightMixing.corollary2_9
 59328  Lemma 3.1  LightMixing.lemma3_1
 30630  Lemma 3.2  LightMixing.lemma3_2
 60125  Theorem 3.3  LightMixing.theorem3_3_standard
 36053  Proposition 4.1  LightMixing.proposition4_1
 33357  Theorem 4.2  LightMixing.theorem4_2_cases
 33527  Theorem 4.2  LightMixing.theorem4_2_cover
 14414  Lemma 4.3  LightMixing.lemma4_3
 36639  Theorem 4.4  LightMixing.theorem4_4
 30365  Lemma 5.1  LightMixing.lemma5_1
 55975  Theorem 5.2  LightMixing.ThreeCut.Data.theorem5_2
 57525  Theorem 5.2  LightMixing.ThreeCut.Model.continuum_with_lebesgue_component
 30943  Proposition 5.3  LightMixing.independentPower_properties
 49839  Proposition 5.4  LightMixing.Exchange.proposition5_4
 53829  Theorem 5.5  LightMixing.Exchange.theorem5_5_example
 46870  Theorem 5.6  LightMixing.Flow.LinearRoof.Model.concrete
 37684  Lemma 5.7  LightMixing.Components.lemma5_7
 38618  Proposition 5.8  LightMixing.Flow.proposition5_8
 43723  Lemma 5.9  LightMixing.Flow.LinearRoof.lemma5_9
 39063  Lemma 5.10  LightMixing.Flow.lemma5_10_suspension
 45495  Proposition 5.11  LightMixing.Components.proposition5_11
 40328  Proposition 5.12  LightMixing.Flow.Suspension.proposition5_12
 63356  Proposition A.1  LightMixing.propositionA_1
 65965  Section 6, virtually abelian groups  LightMixing.Groups.theoremA_duality
 65550  Section 6, solvable counterexample  LightMixing.AffineQ.affine_counterexample
 62949  Remark 2.4, strict inclusion  LightMixing.Gaussian.chacon_strict
 64779  Proposition 4.1  LightMixing.proposition4_1_nonabelian
 33345  Theorem 4.2  LightMixing.theorem4_2_double
 49456  Proposition 5.4  LightMixing.Exchange.Tower.step_conclusions
 69764  Theorem C  LightMixing.FieldDigits.Joint.sharpness_by_finite_fields
 10694  Theorem 2.5  LightMixing.theorem2_5_single
 56688  Theorem 5.5  LightMixing.Exchange.theorem5_5_permutation
 65982  Section 6, virtually abelian multipliers  LightMixing.Groups.theoremA_inclusions
 47310  Proposition 5.12  LightMixing.Flow.Roof.concrete
 68097  Section 5, generalized Chacon transformations  LightMixing.Rank.Data.bounded_gaps
 63012  Sections 1 and 5, Gaussian spectral overlap  LightMixing.Gaussian.disjoint_not_spectral
  6368  Theorem A  Mixing.System.InSupportClosure.minimal

Section index

   184  Mixing.System
   345  Mixing.WeakOperatorCompactness
   490  Mixing.UltrafilterAction
   681  Mixing.NormalOperator
   810  Mixing.MixingFamilies
  1016  Mixing.SpectralDisjointness
  1309  Mixing.Koopman
  1571  Mixing.GeneratedSigma
  1799  Mixing.CountableJoinings
  1854  Mixing.VanDerCorput
  2196  Mixing.JoiningCorrelation
  2600  Mixing.BoundedKoopman
  2906  Mixing.SystemMixing
  2937  Mixing.GeneratedMultiplier
  3222  Mixing.GeneratedClosure
  3420  Mixing.GeneratedFunctional
  3587  Mixing.GeneratedDensity
  3832  Mixing.IdentityDisjointness
  3992  Mixing.GeneratedDisjointness
  4081  Mixing.GenerationAgreement
  4141  Mixing.StrongMixing
  4270  Mixing.MainTheorems
  4340  Mixing.EventMixing
  4476  LightMixing.Support
  4630  LightMixing.Correlation
  4760  LightMixing.Intrinsic
  4865  LightMixing.Trivial
  4966  Mixing.ErgodicBarycenters
  5070  Mixing.JoiningDisintegration
  5255  Mixing.MildMixing
  5428  Mixing.JoiningSpectrum
  5537  Mixing.PartialRigidity
  5669  Mixing.InjectiveLimits
  5748  Mixing.RigidRepresentations
  5858  Mixing.FactorJoiningLift
  6114  LightMixing.Rigid
  6176  LightMixing.Family
  6306  LightMixing.Characteristic
  6382  Mixing.FibreMass
  6545  Mixing.RigidEventBounds
  6682  Mixing.StandardGeneratedFactor
  6932  LightMixing.Standard
  7054  LightMixing.Invariant
  7128  LightMixing.Tight
  7212  LightMixing.Rectangle
  7274  LightMixing.PackingMaximal
  7356  LightMixing.Packing
  7476  LightMixing.LimitCoupling
  7586  LightMixing.Columns
  7646  LightMixing.Tests
  7729  LightMixing.TestWeight
  7794  LightMixing.Balance
  7885  LightMixing.Projection
  7955  LightMixing.PackingFinite
  8030  LightMixing.PackingLimit
  8132  LightMixing.Weighted
  8186  LightMixing.WeightedLimit
  8260  LightMixing.Product
  8349  LightMixing.Independent
  8447  LightMixing.Cross
  8538  LightMixing.Cluster
  8597  LightMixing.Mean
  8662  LightMixing.Translate
  8763  LightMixing.DegreePriority
  8897  LightMixing.DegreeSign
  9002  LightMixing.DegreeWindows
  9126  LightMixing.DegreeFolner
  9226  LightMixing.Folner
  9304  LightMixing.Equivariant
  9382  LightMixing.Replacement
  9438  LightMixing.Sampling
  9494  Mixing.CompactNames
  9583  Mixing.JoiningEmbeddings
  9717  Mixing.KernelIndependentCopies
  9802  Mixing.ConditionalCopiesSystem
  9914  LightMixing.SampleKernel
  9993  LightMixing.KernelSigma
 10058  LightMixing.ZeroSets
 10121  LightMixing.OneDraw
 10199  LightMixing.Moments
 10271  LightMixing.Copies
 10369  LightMixing.Frequency
 10418  LightMixing.SampledEvents
 10508  LightMixing.GraphProjection
 10591  LightMixing.FiniteJoin
 10676  LightMixing.Adjoin
 10747  LightMixing.DegreeVariance
 10833  LightMixing.DegreeSelection
 10930  LightMixing.DegreeSites
 11015  LightMixing.DegreeColor
 11108  LightMixing.DegreeAnchor
 11199  LightMixing.DegreeSlide
 11289  LightMixing.DegreeRigidity
 11427  LightMixing.DegreeSequence
 11524  LightMixing.DegreeAvoidance
 11665  LightMixing.DegreeTags
 11787  LightMixing.DegreeFineColor
 11856  LightMixing.DegreeAnchoredSign
 11960  LightMixing.DegreeGraph
 12070  LightMixing.DegreeFiniteSign
 12211  LightMixing.DegreeSignDense
 12305  LightMixing.DegreeSigns
 12384  LightMixing.DegreeBoundary
 12500  LightMixing.DegreeCocycle
 12654  LightMixing.DegreeDouble
 12787  LightMixing.DegreeObstruction
 12871  LightMixing.ExamplesBinary
 12985  LightMixing.ExamplesBinaryOps
 13084  LightMixing.DegreeMultiplier
 13194  LightMixing.OddLift
 13287  LightMixing.SignBlock
 13363  LightMixing.DegreeStages
 13454  LightMixing.SignWindow
 13518  LightMixing.SignEdge
 13594  LightMixing.SignSplit
 13668  LightMixing.SignTests
 13759  LightMixing.SignUpdate
 13866  LightMixing.SignColours
 13931  LightMixing.SignRealize
 14063  LightMixing.SignStep
 14142  LightMixing.SignSequence
 14264  LightMixing.DegreeDiagonal
 14341  LightMixing.DegreeSignWOT
 14438  LightMixing.SignDecay
 14530  LightMixing.OddMixing
 14574  LightMixing.DegreeCoupling
 14673  LightMixing.DegreeCocycleLimit
 14813  LightMixing.DegreeDoubleLimit
 14893  LightMixing.DegreeRecovery
 15023  LightMixing.DegreeFree
 15128  LightMixing.DegreeSheets
 15220  LightMixing.DegreeEvenOdd
 15350  LightMixing.ExamplesQuarter
 15492  LightMixing.QuarterDiagonal
 15530  LightMixing.OddQuarter
 15593  LightMixing.LimitOperator
 15653  LightMixing.OddProduct
 15736  LightMixing.OddRigid
 15841  LightMixing.Proper
 15904  Mixing.TwoLevelIntegralTower
 16093  Mixing.ChaconTower
 16228  Mixing.ChaconOdometerErgodic
 16321  Mixing.ChaconReturnArithmetic
 16518  Mixing.ChaconReturnDynamics
 16641  Mixing.ChaconWeakLimitRecursion
 17053  Mixing.ChaconTowerClock
 17153  Mixing.ChaconScaleDecomposition
 17447  Mixing.ChaconTailHaar
 17760  Mixing.ChaconSafePrefixes
 17924  Mixing.ChaconSafePrefixMeasure
 18098  Mixing.ChaconTowerPolynomialLimits
 18345  Mixing.ChaconMovingTailTests
 18575  Mixing.ChaconMovingRemainders
 18726  Mixing.ChaconScaleReindex
 18836  Mixing.ChaconKoopmanHeightLimits
 18941  Mixing.ChaconReturnProbability
 19085  Mixing.ChaconEigenvalueEstimate
 19202  Mixing.CyclicSpectral
 19378  Mixing.CyclicMeasure
 19576  Mixing.CyclicL2
 19705  Mixing.SpectralDual
 19846  Mixing.FourierUniqueness
 20035  Mixing.SpectralMeasureClass
 20275  Mixing.SpectralOrthogonality
 20434  Mixing.SpectralMeasureSubmodule
 20620  Mixing.MaximalSpectralVector
 20909  Mixing.CyclicIntertwiner
 21059  Mixing.WeakMixing
 21330  Mixing.FolnerExistence
 21473  Mixing.SupportingJdLG.MeasuredMeans
 21680  Mixing.SupportingJdLG.MeasuredReturns
 21814  Mixing.SupportingJdLG.SeparateAveraging
 22003  Mixing.SupportingJdLG.Core
 22581  Mixing.SupportingJdLG.Stable
 22846  Mixing.SupportingJdLG.StableMeans
 22991  Mixing.SupportingJdLG.StableReturns
 23080  Mixing.SupportingJdLG.StableOperator
 23174  Mixing.SupportingJdLG.StableBiMean
 23345  Mixing.SupportingJdLG.MeasuredTransfer
 23503  Mixing.SupportingJdLG.AverageLimits
 23635  Mixing.SupportingJdLG.MeasuredCriteria
 23769  Mixing.SupportingJdLG.Orbits
 23866  Mixing.SupportingJdLG.ReversibleOrbits
 24096  Mixing.SupportingJdLG.ReversibleAction
 24199  Mixing.SupportingJdLG.ReversibleTopology
 24344  Mixing.SupportingJdLG.ReversibleHaar
 24454  Mixing.SupportingJdLG.FolnerCriteria
 24779  Mixing.SupportingJdLG.FolnerMeasuredMeans
 25040  Mixing.SupportingJdLG.FolnerBanachDensities
 25206  Mixing.SupportingJdLG.DiscreteFolnerVariation
 25469  Mixing.SupportingJdLG.Largeness
 25575  Mixing.SupportingJdLG.Ultrafilters
 26052  Mixing.WeakMixingBridge
 26172  Mixing.SpectralWeakMixing
 26435  Mixing.SpectralTypeTheorem
 26530  Mixing.SpectralTypeDisjointness
 26763  Mixing.CyclicEigenvectors
 26828  Mixing.ChaconWeakMixing
 26965  Mixing.PolynomialLimits
 27019  Mixing.ChaconPolynomialApplication
 27149  Mixing.ChaconHeightConsequences
 27290  Mixing.ChaconAllHeightLimits
 27414  Mixing.ChaconScaleUltrafilters
 27533  Mixing.ChaconScalePeeling
 27655  Mixing.ChaconColumns
 27818  Mixing.ChaconColumnMeasure
 27972  Mixing.ChaconColumnCorrelations
 28103  Mixing.ChaconPrefixDensity
 28250  Mixing.ChaconSubHeight
 28457  Mixing.ChaconColumnOperators
 28635  Mixing.ChaconRemainderOperator
 28748  Mixing.ChaconScaleSignedFactor
 28787  Mixing.ChaconDecayPolynomials
 28990  Mixing.ChaconDecayDigits
 29097  Mixing.ChaconDecayFunctionalCalculus
 29205  Mixing.ChaconDecayOperators
 29391  Mixing.ChaconDecayTermination
 29552  Mixing.ChaconDecayConvex
 29795  Mixing.ChaconScaleClassification
 29892  LightMixing.ExamplesChaconOrbit
 29958  LightMixing.Examples
 30092  LightMixing.ExamplesAverage
 30160  LightMixing.Degree
 30279  LightMixing.ExamplesBridge
 30378  LightMixing.ExamplesFailure
 30445  LightMixing.ExamplesChacon
 30563  LightMixing.GaussianStrict
 30639  LightMixing.ExamplesMild
 30703  LightMixing.ExamplesPower
 30836  LightMixing.ExamplesNonrigidity
 30959  LightMixing.ExamplesChaconMild
 31023  LightMixing.ClassicalExtensions
 31065  LightMixing.DegreeEmbedding
 31132  LightMixing.DegreeRotation
 31205  LightMixing.DegreeRadix
 31332  LightMixing.DegreePruefer
 31464  LightMixing.DegreeCharacters
 31580  LightMixing.DegreeRemote
 31704  LightMixing.DegreeTranslate
 31770  LightMixing.DegreePair
 31833  LightMixing.DegreeAnti
 31896  LightMixing.DegreeBernoulli
 31987  LightMixing.DegreeBernoulliMix
 32085  LightMixing.DegreeBernoulliSquare
 32147  LightMixing.DegreePi
 32259  LightMixing.DegreeRandomAction
 32333  LightMixing.DegreeImpulse
 32445  LightMixing.DegreeBinary
 32561  LightMixing.DegreeCarry
 32673  LightMixing.DegreeStabilizer
 32779  LightMixing.DegreeInvariant
 32865  LightMixing.DegreeQuotient
 33002  LightMixing.DegreeLift
 33095  LightMixing.DegreeCell
 33246  LightMixing.DegreeCountable
 33375  LightMixing.DegreeProduct
 33479  LightMixing.DegreeCover
 33540  LightMixing.DegreePhase
 33626  LightMixing.DegreeJump
 33720  LightMixing.DegreePatch
 33815  LightMixing.DegreeOrbit
 33889  LightMixing.DegreeRefresh
 34002  LightMixing.DegreeSkew
 34096  LightMixing.DegreeCylinders
 34181  LightMixing.DegreeUniform
 34337  LightMixing.DegreeErgodic
 34429  LightMixing.DegreeSplit
 34526  LightMixing.DegreeFibreModel
 34605  LightMixing.DegreeJoiningAC
 34654  LightMixing.DegreeRows
 34743  LightMixing.DegreeFiniteGap
 34808  LightMixing.DegreeSeparate
 34940  LightMixing.ExamplesFlowSingular
 35042  LightMixing.ExamplesFlowCollision
 35128  LightMixing.ExamplesFlowVertical
 35209  LightMixing.ExamplesFlowHahn
 35298  LightMixing.DegreeEscaping
 35386  LightMixing.DegreeParameter
 35465  LightMixing.DegreeDescent
 35544  LightMixing.DegreeDomination
 35639  LightMixing.DegreeTruncate
 35696  LightMixing.DegreeEvaluation
 35759  LightMixing.DegreeGroup
 35839  LightMixing.DegreeParameterEscape
 35927  LightMixing.DegreeSymmetry
 35972  LightMixing.DegreeImpossible
 36036  LightMixing.DegreeTheorem
 36077  LightMixing.SupportDegree
 36120  LightMixing.DegreeTwoPoint
 36183  LightMixing.DegreeRadixLimit
 36272  LightMixing.DegreeRadixSupport
 36371  LightMixing.DegreeRadixErgodic
 36425  LightMixing.DegreeRadixFibre
 36483  LightMixing.DegreeSharp
 36571  LightMixing.DegreeInteger
 36620  LightMixing.DegreeNoFinite
 36661  LightMixing.Separation
 36703  LightMixing.Multiplier
 36772  LightMixing.Duality
 36863  LightMixing.ExamplesInterval
 37025  LightMixing.ExamplesAngle
 37128  LightMixing.ExamplesFlowCountable
 37230  LightMixing.ExamplesFlowSeparate
 37305  LightMixing.ExamplesFlowLabels
 37376  LightMixing.ExamplesComponents
 37500  LightMixing.ExamplesDiagonal
 37566  LightMixing.ExamplesComponentsLimit
 37705  LightMixing.ExamplesFlowDomination
 37829  LightMixing.ExamplesFlowLift
 37900  LightMixing.ExamplesFlowProduct
 37975  LightMixing.ExamplesFlowVariation
 38065  LightMixing.ExamplesFlowCriterion
 38170  LightMixing.ExamplesFlowNames
 38235  LightMixing.ExamplesFlowIndependence
 38325  LightMixing.ExamplesFlowTag
 38406  LightMixing.ExamplesFlowDisjoint
 38478  LightMixing.ExamplesFlowSequence
 38554  LightMixing.ExamplesFlowProposition
 38657  LightMixing.ExamplesFlowPrimitive
 38768  LightMixing.ExamplesFlowCode
 38920  LightMixing.ExamplesFlowAverage
 39030  LightMixing.ExamplesFlowSuspension
 39085  LightMixing.ExamplesFlowEstimates
 39148  LightMixing.ExamplesFlowAtoms
 39247  LightMixing.ExamplesFlowSegment
 39378  LightMixing.ExamplesFlowGap
 39498  LightMixing.ExamplesFlowDisplacement
 39592  LightMixing.ExamplesFlowClass
 39695  LightMixing.ExamplesFlowBounded
 39752  LightMixing.ExamplesSuspension
 39822  LightMixing.ExamplesSuspensionDisplacement
 39904  LightMixing.ExamplesSuspensionRounding
 39953  LightMixing.ExamplesSuspensionFree
 40026  LightMixing.ExamplesSuspensionErgodic
 40115  LightMixing.ExamplesSuspensionReturns
 40177  LightMixing.ExamplesSuspensionMean
 40224  LightMixing.ExamplesSuspensionTranslation
 40304  LightMixing.ExamplesSuspensionProposition
 40356  LightMixing.ExamplesRoofWorld
 40483  LightMixing.ExamplesRoofOrbit
 40594  LightMixing.ExamplesRoofDescent
 40706  LightMixing.ExamplesRoofArea
 40757  LightMixing.ExamplesRoofModel
 40838  LightMixing.ExchangeGrid
 40932  LightMixing.ExchangeSaw
 41050  LightMixing.ExchangeDenominators
 41109  LightMixing.ExchangeCircle
 41189  LightMixing.ExamplesLinearRoof
 41252  LightMixing.ExamplesStepVisits
 41334  LightMixing.ExamplesStepFlow
 41417  LightMixing.ExamplesGoldenField
 41496  LightMixing.ExamplesContinuant
 41552  LightMixing.ExamplesThueMorse
 41633  LightMixing.ExamplesDoubleRoof
 41719  LightMixing.ExamplesKeanePrefixes
 41780  LightMixing.ExamplesKeaneExpansion
 41875  LightMixing.ExamplesKeaneQuad
 41967  LightMixing.ExamplesKeaneBound
 42047  LightMixing.ExamplesConvergent
 42130  LightMixing.ExamplesKeaneCommon
 42172  LightMixing.ExamplesKeaneIndependence
 42240  LightMixing.ExamplesTorusCover
 42324  LightMixing.ExamplesTorusLine
 42395  LightMixing.ExamplesTorusErgodic
 42455  LightMixing.ExamplesTimeInheritance
 42506  LightMixing.ExamplesRotationType
 42589  LightMixing.ExamplesGoldenRoots
 42633  LightMixing.ExamplesGoldenIndependence
 42690  LightMixing.ExamplesRoofApplications
 42757  LightMixing.ExamplesShearPlane
 42845  LightMixing.ExamplesShearRectangles
 42900  LightMixing.ExamplesShearGraphs
 42991  LightMixing.ExamplesShearMarginal
 43052  LightMixing.ExamplesShearCrossings
 43113  LightMixing.ExamplesShearCut
 43188  LightMixing.ExamplesShearShift
 43248  LightMixing.ExamplesShearUniform
 43306  LightMixing.ExamplesShearResidual
 43372  LightMixing.ExamplesShearGood
 43441  LightMixing.ExamplesShearCost
 43501  LightMixing.ExamplesShearRegular
 43545  LightMixing.ExamplesShearCompact
 43606  LightMixing.ExamplesShearVariation
 43672  LightMixing.ExamplesShear
 43738  LightMixing.ExamplesShearCore
 43813  LightMixing.ExamplesShearPeriod
 43914  LightMixing.ExamplesShearContinuity
 43981  LightMixing.ExamplesShearPeriodic
 44057  LightMixing.ExamplesShearErgodic
 44123  Mixing.RigidGeneratedSystems
 44282  LightMixing.ExamplesShearMild
 44373  LightMixing.ExamplesFamilyEvent
 44457  LightMixing.ExamplesLinearMultiplier
 44520  LightMixing.ExamplesCitedFlows
 44580  LightMixing.ExamplesFlowFuture
 44652  LightMixing.ExamplesFlowFinite
 44811  LightMixing.ExamplesErgodicSplit
 44901  LightMixing.ExamplesErgodicProduct
 44960  LightMixing.ExamplesErgodicAlternative
 45048  LightMixing.ExamplesErgodicProjection
 45155  LightMixing.ExamplesErgodicAverage
 45250  LightMixing.ExamplesErgodicStatistic
 45323  LightMixing.ExamplesErgodicDecomposition
 45419  LightMixing.ExamplesErgodicPartial
 45472  LightMixing.ExamplesErgodicProposition
 45547  LightMixing.ExamplesDescentChart
 45617  LightMixing.ExamplesDescentUnit
 45694  LightMixing.ExamplesDescentErgodic
 45745  LightMixing.ExamplesDescentLaw
 45816  LightMixing.ExamplesDescentJoining
 45883  LightMixing.ExamplesDescentKernel
 45950  LightMixing.ExamplesDescentSkew
 46035  LightMixing.ExamplesDescentVertical
 46082  LightMixing.ExamplesDescentTimeOne
 46150  LightMixing.ExamplesDescentMultiplier
 46190  LightMixing.ExamplesFamilyCylinders
 46291  LightMixing.ExamplesLinearTheorem
 46373  LightMixing.ExamplesLinearWorld
 46485  LightMixing.ExamplesLinearArea
 46577  LightMixing.ExamplesLinearOrbit
 46686  LightMixing.ExamplesLinearDescent
 46793  LightMixing.ExamplesLinearModel
 46894  LightMixing.ExamplesDescentLinear
 46989  LightMixing.ExamplesIntervalSteps
 47041  LightMixing.ExamplesLinearNoPR
 47095  LightMixing.ExamplesReversal
 47175  LightMixing.ExamplesRoofFractions
 47291  LightMixing.ExamplesRoofTheorem
 47328  LightMixing.ExamplesSheetIndependence
 47413  LightMixing.ExamplesSheetSelection
 47476  LightMixing.ExamplesSheetPositive
 47515  LightMixing.ExamplesSheetMild
 47582  LightMixing.ExamplesStepChange
 47637  LightMixing.ExamplesVerticalFlows
 47709  LightMixing.ExchangeRoof
 47812  LightMixing.GaussianLaplace
 47927  LightMixing.GaussianShift
 48063  LightMixing.GaussianTilt
 48182  LightMixing.GaussianVectors
 48314  LightMixing.GaussianTotal
 48427  LightMixing.GaussianWeak
 48517  LightMixing.ExchangeEvents
 48633  LightMixing.ExchangeCode
 48748  LightMixing.ExchangePairs
 48850  LightMixing.ExchangeTriple
 48974  LightMixing.ExchangeLimits
 49078  LightMixing.ExchangePolynomial
 49184  LightMixing.ExchangeBounded
 49269  LightMixing.ExchangePeriodic
 49381  LightMixing.ExchangeFree
 49468  LightMixing.ExchangeChart
 49550  LightMixing.ExchangeReversal
 49666  LightMixing.ExchangePatch
 49767  LightMixing.ExchangeThree
 49848  LightMixing.ExchangeFive
 49964  LightMixing.ExchangeCuts
 50077  LightMixing.ExchangeQuadratic
 50208  LightMixing.ExchangeSeparation
 50307  LightMixing.ExchangeWindows
 50403  LightMixing.ExchangeFiveCode
 50472  LightMixing.ExchangeCompare
 50591  LightMixing.ExchangeRepeats
 50705  LightMixing.ExchangeStable
 50817  LightMixing.ExchangeMild
 50929  LightMixing.ExchangeBias
 51039  LightMixing.ExchangeLabels
 51156  LightMixing.ExchangeTests
 51271  LightMixing.ExchangeBackward
 51360  LightMixing.ExchangeTotal
 51453  LightMixing.ExchangeJoint
 51555  LightMixing.ExchangeSeparate
 51640  LightMixing.ExchangeTrigger
 51746  LightMixing.ExchangeComponents
 51803  LightMixing.ExchangeInverse
 51842  LightMixing.ExchangeMirror
 51961  LightMixing.ExchangeReflection
 52045  LightMixing.ExchangeRecords
 52193  LightMixing.ExchangeArcs
 52295  LightMixing.ExchangeOverlap
 52367  LightMixing.ExchangeGaps
 52451  LightMixing.ExchangeTwo
 52573  LightMixing.ExchangeStack
 52720  LightMixing.ExchangeHalf
 52851  LightMixing.ExchangeAlternative
 52955  LightMixing.ExchangeCyclic
 53109  LightMixing.ExchangeSample
 53214  LightMixing.ExchangeEnergy
 53297  LightMixing.ExchangeCollapse
 53370  LightMixing.ExchangeOrder
 53504  LightMixing.ExchangeConcrete
 53576  LightMixing.ExchangeRepresentation
 53661  LightMixing.ExchangeJoin
 53778  LightMixing.ExchangeMain
 53838  LightMixing.ThreeCutTower
 53951  LightMixing.ThreeCutNames
 54039  LightMixing.ThreeCutTable
 54091  LightMixing.ThreeCutColumn
 54164  LightMixing.ThreeCutPlace
 54246  LightMixing.ThreeCutIndex
 54333  LightMixing.ThreeCutLevels
 54431  LightMixing.ThreeCutInterval
 54504  LightMixing.ThreeCutAdjacent
 54582  LightMixing.ThreeCutSuccessor
 54668  LightMixing.ThreeCutMeasure
 54763  LightMixing.ThreeCutAction
 54821  LightMixing.ThreeCutModel
 54911  LightMixing.ThreeCutJoint
 55066  LightMixing.ThreeCutBlock
 55140  LightMixing.ThreeCutTests
 55252  LightMixing.ThreeCutErgodic
 55346  LightMixing.ThreeCutFree
 55423  LightMixing.ThreeCutGap
 55525  LightMixing.ThreeCutRigid
 55607  LightMixing.ThreeCutStep
 55700  LightMixing.ThreeCutLevel
 55783  LightMixing.ThreeCutCorrelation
 55857  LightMixing.ThreeCutOperator
 55927  LightMixing.ThreeCutMild
 55999  LightMixing.ThreeCutDisjoint
 56109  LightMixing.MildProduct
 56174  LightMixing.MiddleDisjoint
 56251  LightMixing.ThreeCutContinuum
 56355  LightMixing.ExchangeThreeCut
 56435  LightMixing.ExchangeExtensions
 56502  LightMixing.ExchangeExtrasDistribution
 56622  LightMixing.ExchangeExtrasPermutations
 56695  LightMixing.ExchangeNegative
 56896  LightMixing.FairMoments
 56946  LightMixing.FairWindow
 57030  LightMixing.FairTests
 57117  LightMixing.FairStep
 57175  LightMixing.FairSequence
 57286  LightMixing.FairDecay
 57365  LightMixing.FairOrbit
 57456  LightMixing.FairExtensions
 57546  LightMixing.GaussianProjective
 57728  LightMixing.GaussianEmpirical
 57803  LightMixing.GaussianTower
 57935  LightMixing.GaussianLabels
 58025  LightMixing.GaussianPair
 58116  LightMixing.GaussianPattern
 58209  LightMixing.GaussianChoose
 58313  LightMixing.GaussianControls
 58426  LightMixing.GaussianBlock
 58539  LightMixing.GaussianInductionFilter
 58601  LightMixing.GaussianInduction
 58719  LightMixing.GaussianInductionMild
 58868  LightMixing.GaussianReal
 59055  LightMixing.GaussianExistence
 59201  LightMixing.GaussianJoint
 59313  LightMixing.GaussianPositive
 59341  LightMixing.GaussianCoupling
 59434  LightMixing.GaussianOperator
 59553  LightMixing.GaussianSystem
 59650  LightMixing.GaussianEvents
 59756  LightMixing.GaussianReplacement
 59816  LightMixing.GaussianKoopman
 59908  LightMixing.GaussianStandard
 60022  LightMixing.GaussianTransfer
 60106  LightMixing.GaussianTheoremB
 60166  LightMixing.GaussianChacon
 60199  LightMixing.GaussianAppendix
 60311  LightMixing.GaussianLayer
 60456  LightMixing.GaussianStationary
 60553  LightMixing.GaussianDensity
 60624  LightMixing.GaussianEstimate
 60720  LightMixing.GaussianAverage
 60810  LightMixing.GaussianTowerMild
 60904  LightMixing.GaussianTowerExample
 60987  LightMixing.GaussianBlockStep
 61073  LightMixing.GaussianCycle
 61213  LightMixing.GaussianActive
 61298  LightMixing.GaussianContrast
 61380  LightMixing.GaussianOrders
 61468  LightMixing.GaussianWalk
 61523  LightMixing.GaussianCyclicCarry
 61637  LightMixing.GaussianInitial
 61750  LightMixing.GaussianCyclicBlock
 61822  LightMixing.GaussianDenseRange
 61937  LightMixing.GaussianExtrasFlatten
 61987  LightMixing.GaussianExtrasMultipliers
 62059  LightMixing.GaussianExtrasCharacteristic
 62158  LightMixing.GaussianExtrasComplex
 62267  LightMixing.GaussianExtrasCoordinates
 62375  LightMixing.GaussianExtrasPower
 62457  LightMixing.GaussianExtrasQuantization
 62536  LightMixing.GaussianExtrasRigidity
 62620  LightMixing.GaussianExtrasStandard
 62733  LightMixing.GaussianFirst
 62817  LightMixing.GaussianGenerated
 62870  LightMixing.GaussianStrictExamples
 62968  LightMixing.GaussianExtrasSpectral
 63031  LightMixing.GaussianExtrasWeakLimits
 63098  LightMixing.GaussianPack
 63224  LightMixing.GaussianPrimeBlock
 63326  LightMixing.GaussianGeneral
 63398  LightMixing.GroupsOperator
 63506  LightMixing.GroupsCorrelation
 63687  LightMixing.GroupsSupport
 63821  LightMixing.GroupsIntrinsic
 63929  LightMixing.GroupsJoining
 64052  LightMixing.GroupsFamily
 64182  LightMixing.GroupsClosure
 64258  LightMixing.GroupsOrbit
 64346  LightMixing.GroupsStandard
 64489  LightMixing.GroupDegreeModel
 64562  LightMixing.GroupDegreeOperator
 64657  LightMixing.GroupDegreeDiagonal
 64761  LightMixing.GroupDegree
 64816  LightMixing.GroupsAffine
 64951  LightMixing.GroupsClasses
 65029  LightMixing.GroupsCosets
 65125  LightMixing.GroupsFlip
 65279  LightMixing.GroupsIndependence
 65365  LightMixing.GroupsQuotientMix
 65438  LightMixing.GroupsGenerated
 65533  LightMixing.GroupsCounterexample
 65567  LightMixing.GroupsFair
 65635  LightMixing.GroupsRestriction
 65713  LightMixing.GroupsPrescribed
 65803  LightMixing.GroupsRelative
 65895  LightMixing.GroupsVirtuallyAbelian
 66009  LightMixing.GroupsFamilyMultipliers
 66080  LightMixing.GroupsWalsh
 66192  LightMixing.GroupsWords
 66281  LightMixing.GroupsWalshTotal
 66378  LightMixing.GroupsWalshBasis
 66464  LightMixing.GroupsNoncommuting
 66584  LightMixing.JointFactor
 66659  LightMixing.Largest
 66758  LightMixing.Mild
 66849  LightMixing.RangeIdentity
 66928  LightMixing.RankPlan
 67028  LightMixing.RankTower
 67133  LightMixing.RankMove
 67214  LightMixing.RankInterior
 67299  LightMixing.RankSlices
 67373  LightMixing.RankFrequencies
 67473  LightMixing.RankCounts
 67543  LightMixing.RankLevel
 67633  LightMixing.RankApprox
 67726  LightMixing.RankCorrelation
 67777  LightMixing.RankOperator
 67825  LightMixing.RankSupport
 67897  LightMixing.RankSingle
 67981  LightMixing.RankGapSeries
 68063  LightMixing.RankChacon
 68115  LightMixing.RankFieldBase
 68248  LightMixing.RankFieldAlphabet
 68296  LightMixing.RankFieldCarry
 68407  LightMixing.RankFieldPhase
 68494  LightMixing.RankFieldJump
 68602  LightMixing.RankFieldPatch
 68700  LightMixing.RankFieldRefresh
 68813  LightMixing.RankFieldProduct
 68910  LightMixing.RankFieldAverage
 68958  LightMixing.RankFieldCharacter
 69018  LightMixing.RankFieldSkew
 69110  LightMixing.RankFieldProjection
 69216  LightMixing.RankFieldCondExp
 69265  LightMixing.RankFieldCylinders
 69359  LightMixing.RankFieldLimit
 69452  LightMixing.RankFieldMatches
 69535  LightMixing.RankFieldSupport
 69617  LightMixing.RankFieldErgodic
 69673  LightMixing.RankFieldFibre
 69733  LightMixing.RankFieldSharp
 69776  LightMixing.RankFieldWOT
 69877  LightMixing.RankFieldConstruction

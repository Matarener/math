# Direct Lean imports

[Guide](README.md) · [Theorem catalogue](topics/README.md)

Start at [MCSPAudit.lean](MCSPAudit.lean). Follow each link to its source file. The table records direct project imports. Library imports from the Lean toolchain are omitted.

**Root imports**  [Early](MCSPAudit/Early.lean), [Pitfalls](MCSPAudit/Pitfalls.lean), [FieldControls](MCSPAudit/FieldControls.lean), [RRExample](MCSPAudit/RRExample.lean), [RRCusp](MCSPAudit/RRCusp.lean), [RRFinal](MCSPAudit/RRFinal.lean), [WSRamification](MCSPAudit/WSRamification.lean), [SAFinite](MCSPAudit/SAFinite.lean), [OMain](MCSPAudit/OMain.lean), [IJoint](MCSPAudit/IJoint.lean), [ZExample](MCSPAudit/ZExample.lean), [YChain](MCSPAudit/YChain.lean)

## 01 · Register programs and physical gates

| Module | Direct project imports |
|---|---|
| [ChainRoute](MCSPAudit/ChainRoute.lean) | [Physical](MCSPAudit/Physical.lean) |
| [Chop](MCSPAudit/Chop.lean) | [Cut](MCSPAudit/Cut.lean) |
| [Coverage](MCSPAudit/Coverage.lean) | [Register](MCSPAudit/Register.lean), [Final](MCSPAudit/Final.lean) |
| [Cut](MCSPAudit/Cut.lean) | [Linearize](MCSPAudit/Linearize.lean) |
| [Forest](MCSPAudit/Forest.lean) | [Columns](MCSPAudit/Columns.lean) |
| [Guards](MCSPAudit/Guards.lean) | [Trees](MCSPAudit/Trees.lean) |
| [Hits](MCSPAudit/Hits.lean) | [Bounds](MCSPAudit/Bounds.lean) |
| [Integration](MCSPAudit/Integration.lean) | [Normalize](MCSPAudit/Normalize.lean) |
| [Linearize](MCSPAudit/Linearize.lean) | [Trees](MCSPAudit/Trees.lean) |
| [Lowering](MCSPAudit/Lowering.lean) | [Mark](MCSPAudit/Mark.lean) |
| [Mark](MCSPAudit/Mark.lean) | [Chop](MCSPAudit/Chop.lean), [Price](MCSPAudit/Price.lean) |
| [Normalize](MCSPAudit/Normalize.lean) | [Coverage](MCSPAudit/Coverage.lean) |
| [Physical](MCSPAudit/Physical.lean) | [Lowering](MCSPAudit/Lowering.lean), [Routing](MCSPAudit/Routing.lean) |
| [Register](MCSPAudit/Register.lean) | [Static](MCSPAudit/Static.lean) |
| [Routing](MCSPAudit/Routing.lean) | [Bounds](MCSPAudit/Bounds.lean), [Select](MCSPAudit/Select.lean) |
| [Select](MCSPAudit/Select.lean) | [Guards](MCSPAudit/Guards.lean) |
| [Static](MCSPAudit/Static.lean) | [ChainRoute](MCSPAudit/ChainRoute.lean) |
| [Trees](MCSPAudit/Trees.lean) | None |

## 02 · Packing and the first coupling

| Module | Direct project imports |
|---|---|
| [Exact](MCSPAudit/Exact.lean) | [MeanLoss](MCSPAudit/MeanLoss.lean) |
| [Masks](MCSPAudit/Masks.lean) | [RepairTests](MCSPAudit/RepairTests.lean) |
| [MeanLoss](MCSPAudit/MeanLoss.lean) | [WireIdentity](MCSPAudit/WireIdentity.lean) |
| [NormalizePair](MCSPAudit/NormalizePair.lean) | [Packing](MCSPAudit/Packing.lean) |
| [Packing](MCSPAudit/Packing.lean) | [Masks](MCSPAudit/Masks.lean) |
| [PackingTests](MCSPAudit/PackingTests.lean) | [SourceLoss](MCSPAudit/SourceLoss.lean) |
| [PairBound](MCSPAudit/PairBound.lean) | [Superpose](MCSPAudit/Superpose.lean) |
| [PairModel](MCSPAudit/PairModel.lean) | [NormalizePair](MCSPAudit/NormalizePair.lean) |
| [Section3](MCSPAudit/Section3.lean) | [Exact](MCSPAudit/Exact.lean) |
| [Selection](MCSPAudit/Selection.lean) | [PairModel](MCSPAudit/PairModel.lean) |
| [SourceLoss](MCSPAudit/SourceLoss.lean) | [Section3](MCSPAudit/Section3.lean) |
| [Superpose](MCSPAudit/Superpose.lean) | [Selection](MCSPAudit/Selection.lean) |
| [WireIdentity](MCSPAudit/WireIdentity.lean) | [PairBound](MCSPAudit/PairBound.lean) |

## 03 · Spectral control of literal errors

| Module | Direct project imports |
|---|---|
| [AdviceCost](MCSPAudit/AdviceCost.lean) | [GateWeights](MCSPAudit/GateWeights.lean) |
| [AffineSample](MCSPAudit/AffineSample.lean) | [TestNoise](MCSPAudit/TestNoise.lean) |
| [Detection](MCSPAudit/Detection.lean) | [SquareDistance](MCSPAudit/SquareDistance.lean) |
| [Expand](MCSPAudit/Expand.lean) | [Six](MCSPAudit/Six.lean) |
| [Fourier](MCSPAudit/Fourier.lean) | [Literal](MCSPAudit/Literal.lean) |
| [GateWeights](MCSPAudit/GateWeights.lean) | [Spectrum](MCSPAudit/Spectrum.lean) |
| [Literal](MCSPAudit/Literal.lean) | [Residual](MCSPAudit/Residual.lean) |
| [LocalTest](MCSPAudit/LocalTest.lean) | [Section4](MCSPAudit/Section4.lean) |
| [Moments](MCSPAudit/Moments.lean) | [Expand](MCSPAudit/Expand.lean) |
| [Residual](MCSPAudit/Residual.lean) | [Moments](MCSPAudit/Moments.lean) |
| [Section4](MCSPAudit/Section4.lean) | [AdviceCost](MCSPAudit/AdviceCost.lean) |
| [Six](MCSPAudit/Six.lean) | [Sums](MCSPAudit/Sums.lean) |
| [Spectrum](MCSPAudit/Spectrum.lean) | [Fourier](MCSPAudit/Fourier.lean) |
| [SquareDistance](MCSPAudit/SquareDistance.lean) | [AffineSample](MCSPAudit/AffineSample.lean) |
| [Sums](MCSPAudit/Sums.lean) | [PackingTests](MCSPAudit/PackingTests.lean) |
| [TestNoise](MCSPAudit/TestNoise.lean) | [LocalTest](MCSPAudit/LocalTest.lean) |

## 04 · Repairs and the affine system

| Module | Direct project imports |
|---|---|
| [Collect](MCSPAudit/Collect.lean) | [Comparisons](MCSPAudit/Comparisons.lean) |
| [Comparisons](MCSPAudit/Comparisons.lean) | [FirstAND](MCSPAudit/FirstAND.lean) |
| [Conditional](MCSPAudit/Conditional.lean) | [Collect](MCSPAudit/Collect.lean) |
| [Consequence](MCSPAudit/Consequence.lean) | [Three](MCSPAudit/Three.lean) |
| [Fanout](MCSPAudit/Fanout.lean) | [Integration](MCSPAudit/Integration.lean) |
| [FirstAND](MCSPAudit/FirstAND.lean) | [Formal](MCSPAudit/Formal.lean) |
| [Formal](MCSPAudit/Formal.lean) | [Ledger](MCSPAudit/Ledger.lean) |
| [Ledger](MCSPAudit/Ledger.lean) | [Fanout](MCSPAudit/Fanout.lean) |
| [Pruning](MCSPAudit/Pruning.lean) | [Consequence](MCSPAudit/Consequence.lean) |
| [RepairTests](MCSPAudit/RepairTests.lean) | [Pruning](MCSPAudit/Pruning.lean) |
| [Three](MCSPAudit/Three.lean) | [Conditional](MCSPAudit/Conditional.lean) |

## 05 · Finite reduction and failure examples

| Module | Direct project imports |
|---|---|
| [Bounds](MCSPAudit/Bounds.lean) | [Guards](MCSPAudit/Guards.lean), [Price](MCSPAudit/Price.lean) |
| [Columns](MCSPAudit/Columns.lean) | [Trees](MCSPAudit/Trees.lean) |
| [Early](MCSPAudit/Early.lean) | None |
| [Final](MCSPAudit/Final.lean) | [Routing](MCSPAudit/Routing.lean), [Hits](MCSPAudit/Hits.lean), [Linearize](MCSPAudit/Linearize.lean) |
| [Pitfalls](MCSPAudit/Pitfalls.lean) | [Price](MCSPAudit/Price.lean) |
| [Price](MCSPAudit/Price.lean) | [Forest](MCSPAudit/Forest.lean) |

## 06 · The quantitative XOR argument

| Module | Direct project imports |
|---|---|
| [AboveTwo](MCSPAudit/AboveTwo.lean) | [XThreshold](MCSPAudit/XThreshold.lean) |
| [XBalls](MCSPAudit/XBalls.lean) | [XChecks](MCSPAudit/XChecks.lean) |
| [XBias](MCSPAudit/XBias.lean) | [XBuild](MCSPAudit/XBuild.lean) |
| [XBuild](MCSPAudit/XBuild.lean) | [XRows](MCSPAudit/XRows.lean) |
| [XChecks](MCSPAudit/XChecks.lean) | [XRandom](MCSPAudit/XRandom.lean) |
| [XDensity](MCSPAudit/XDensity.lean) | [XGraph](MCSPAudit/XGraph.lean) |
| [XEnd](MCSPAudit/XEnd.lean) | [XBalls](MCSPAudit/XBalls.lean) |
| [XGain](MCSPAudit/XGain.lean) | [XGeneral](MCSPAudit/XGeneral.lean) |
| [XGeneral](MCSPAudit/XGeneral.lean) | [AboveTwo](MCSPAudit/AboveTwo.lean) |
| [XGraph](MCSPAudit/XGraph.lean) | [XTree](MCSPAudit/XTree.lean) |
| [XMean](MCSPAudit/XMean.lean) | [XRaw](MCSPAudit/XRaw.lean) |
| [XMoves](MCSPAudit/XMoves.lean) | [Detection](MCSPAudit/Detection.lean) |
| [XorLemma](MCSPAudit/XorLemma.lean) | [XProgram](MCSPAudit/XProgram.lean) |
| [XProgram](MCSPAudit/XProgram.lean) | [XMean](MCSPAudit/XMean.lean) |
| [XRandom](MCSPAudit/XRandom.lean) | [XGain](MCSPAudit/XGain.lean) |
| [XRaw](MCSPAudit/XRaw.lean) | [XDensity](MCSPAudit/XDensity.lean) |
| [XRows](MCSPAudit/XRows.lean) | [XMoves](MCSPAudit/XMoves.lean) |
| [XThreshold](MCSPAudit/XThreshold.lean) | [XorLemma](MCSPAudit/XorLemma.lean) |
| [XTree](MCSPAudit/XTree.lean) | [XWalk](MCSPAudit/XWalk.lean) |
| [XWalk](MCSPAudit/XWalk.lean) | [XBias](MCSPAudit/XBias.lean) |

## 07 · Product codes and encoder cost

| Module | Direct project imports |
|---|---|
| [CodeBasic](MCSPAudit/CodeBasic.lean) | [XEnd](MCSPAudit/XEnd.lean) |
| [CodeChange](MCSPAudit/CodeChange.lean) | [CodeOuter](MCSPAudit/CodeOuter.lean) |
| [CodeColumns](MCSPAudit/CodeColumns.lean) | [CodeFamily](MCSPAudit/CodeFamily.lean) |
| [CodeCost](MCSPAudit/CodeCost.lean) | [CodeTensor](MCSPAudit/CodeTensor.lean) |
| [CodeEnd](MCSPAudit/CodeEnd.lean) | [CodeExample](MCSPAudit/CodeExample.lean), [CodePlaces](MCSPAudit/CodePlaces.lean) |
| [CodeExample](MCSPAudit/CodeExample.lean) | [CodeChange](MCSPAudit/CodeChange.lean) |
| [CodeFamily](MCSPAudit/CodeFamily.lean) | [CodeTower](MCSPAudit/CodeTower.lean) |
| [CodeFilter](MCSPAudit/CodeFilter.lean) | [CodeChange](MCSPAudit/CodeChange.lean) |
| [CodeGap](MCSPAudit/CodeGap.lean) | [CodeSpan](MCSPAudit/CodeSpan.lean) |
| [CodeInner](MCSPAudit/CodeInner.lean) | [CodeGap](MCSPAudit/CodeGap.lean) |
| [CodeOuter](MCSPAudit/CodeOuter.lean) | [CodeInner](MCSPAudit/CodeInner.lean) |
| [CodePad](MCSPAudit/CodePad.lean) | [CodeCost](MCSPAudit/CodeCost.lean) |
| [CodePair](MCSPAudit/CodePair.lean) | [CodeEnd](MCSPAudit/CodeEnd.lean) |
| [CodePlaces](MCSPAudit/CodePlaces.lean) | [CodeFilter](MCSPAudit/CodeFilter.lean) |
| [CodePower](MCSPAudit/CodePower.lean) | [CodePad](MCSPAudit/CodePad.lean) |
| [CodeSpan](MCSPAudit/CodeSpan.lean) | [CodeColumns](MCSPAudit/CodeColumns.lean) |
| [CodeTensor](MCSPAudit/CodeTensor.lean) | [Systematic](MCSPAudit/Systematic.lean) |
| [CodeTower](MCSPAudit/CodeTower.lean) | [CodePower](MCSPAudit/CodePower.lean) |
| [Systematic](MCSPAudit/Systematic.lean) | [CodeBasic](MCSPAudit/CodeBasic.lean) |

## 08 · The local map over the field of 512 elements

| Module | Direct project imports |
|---|---|
| [FieldCertificate](MCSPAudit/FieldCertificate.lean) | [FieldCycle](MCSPAudit/FieldCycle.lean) |
| [FieldControls](MCSPAudit/FieldControls.lean) | [FieldShift](MCSPAudit/FieldShift.lean) |
| [FieldCycle](MCSPAudit/FieldCycle.lean) | [FieldLaws](MCSPAudit/FieldLaws.lean) |
| [FieldEnd](MCSPAudit/FieldEnd.lean) | [FieldCertificate](MCSPAudit/FieldCertificate.lean) |
| [FieldFast](MCSPAudit/FieldFast.lean) | [FieldRun](MCSPAudit/FieldRun.lean) |
| [FieldIdentity](MCSPAudit/FieldIdentity.lean) | [FieldMul](MCSPAudit/FieldMul.lean), [FieldOps](MCSPAudit/FieldOps.lean), [FieldFast](MCSPAudit/FieldFast.lean) |
| [FieldLaws](MCSPAudit/FieldLaws.lean) | [FieldIdentity](MCSPAudit/FieldIdentity.lean) |
| [FieldMasks](MCSPAudit/FieldMasks.lean) | [CodePair](MCSPAudit/CodePair.lean) |
| [FieldMul](MCSPAudit/FieldMul.lean) | [FieldMasks](MCSPAudit/FieldMasks.lean) |
| [FieldOps](MCSPAudit/FieldOps.lean) | [FieldRun](MCSPAudit/FieldRun.lean) |
| [FieldRun](MCSPAudit/FieldRun.lean) | [FieldMasks](MCSPAudit/FieldMasks.lean) |
| [FieldShift](MCSPAudit/FieldShift.lean) | [FieldCertificate](MCSPAudit/FieldCertificate.lean) |

## 09 · Pole orders and rational evaluations

| Module | Direct project imports |
|---|---|
| [RRCosets](MCSPAudit/RRCosets.lean) | [RRPlace](MCSPAudit/RRPlace.lean) |
| [RRCount](MCSPAudit/RRCount.lean) | [RRCosets](MCSPAudit/RRCosets.lean) |
| [RRCusp](MCSPAudit/RRCusp.lean) | [RRLine](MCSPAudit/RRLine.lean), [RRSubring](MCSPAudit/RRSubring.lean) |
| [RRDegree](MCSPAudit/RRDegree.lean) | [RREval](MCSPAudit/RREval.lean) |
| [RREval](MCSPAudit/RREval.lean) | [RRPoly](MCSPAudit/RRPoly.lean) |
| [RRExample](MCSPAudit/RRExample.lean) | [RRLine](MCSPAudit/RRLine.lean) |
| [RRFinal](MCSPAudit/RRFinal.lean) | [RRRate](MCSPAudit/RRRate.lean) |
| [RRGenus](MCSPAudit/RRGenus.lean) | [RRParts](MCSPAudit/RRParts.lean) |
| [RRIntrinsic](MCSPAudit/RRIntrinsic.lean) | [RRTower](MCSPAudit/RRTower.lean) |
| [RRLayers](MCSPAudit/RRLayers.lean) | [RRZeros](MCSPAudit/RRZeros.lean) |
| [RRLine](MCSPAudit/RRLine.lean) | [RRDegree](MCSPAudit/RRDegree.lean) |
| [RRLocal](MCSPAudit/RRLocal.lean) | [RRIntrinsic](MCSPAudit/RRIntrinsic.lean) |
| [RRParts](MCSPAudit/RRParts.lean) | [RRLayers](MCSPAudit/RRLayers.lean) |
| [RRPlace](MCSPAudit/RRPlace.lean) | [FieldEnd](MCSPAudit/FieldEnd.lean) |
| [RRPoly](MCSPAudit/RRPoly.lean) | [RRTower](MCSPAudit/RRTower.lean) |
| [RRRate](MCSPAudit/RRRate.lean) | [RRLocal](MCSPAudit/RRLocal.lean) |
| [RRSeparate](MCSPAudit/RRSeparate.lean) | [RRCount](MCSPAudit/RRCount.lean) |
| [RRSubring](MCSPAudit/RRSubring.lean) | [RRIntrinsic](MCSPAudit/RRIntrinsic.lean) |
| [RRTower](MCSPAudit/RRTower.lean) | [RRGenus](MCSPAudit/RRGenus.lean) |
| [RRZeros](MCSPAudit/RRZeros.lean) | [RRSeparate](MCSPAudit/RRSeparate.lean) |

## 10 · Weierstrass gaps and projections

| Module | Direct project imports |
|---|---|
| [WSCount](MCSPAudit/WSCount.lean) | [RRFinal](MCSPAudit/RRFinal.lean) |
| [WSEnd](MCSPAudit/WSEnd.lean) | [WSSample](MCSPAudit/WSSample.lean) |
| [WSGrowth](MCSPAudit/WSGrowth.lean) | [WSSplit](MCSPAudit/WSSplit.lean) |
| [WSGS](MCSPAudit/WSGS.lean) | [WSGrowth](MCSPAudit/WSGrowth.lean) |
| [WSInterpolation](MCSPAudit/WSInterpolation.lean) | [WSProjection](MCSPAudit/WSProjection.lean) |
| [WSKummer](MCSPAudit/WSKummer.lean) | [WSRows](MCSPAudit/WSRows.lean) |
| [WSLevel](MCSPAudit/WSLevel.lean) | [WSKummer](MCSPAudit/WSKummer.lean) |
| [WSMain](MCSPAudit/WSMain.lean) | [WSEnd](MCSPAudit/WSEnd.lean), [WSShared](MCSPAudit/WSShared.lean) |
| [WSProjection](MCSPAudit/WSProjection.lean) | [WSGS](MCSPAudit/WSGS.lean) |
| [WSRamification](MCSPAudit/WSRamification.lean) | [WSMain](MCSPAudit/WSMain.lean) |
| [WSRows](MCSPAudit/WSRows.lean) | [WSCount](MCSPAudit/WSCount.lean) |
| [WSSample](MCSPAudit/WSSample.lean) | [WSInterpolation](MCSPAudit/WSInterpolation.lean) |
| [WSShared](MCSPAudit/WSShared.lean) | None |
| [WSSplit](MCSPAudit/WSSplit.lean) | [WSLevel](MCSPAudit/WSLevel.lean) |

## 11 · Sampling with two-sided error

| Module | Direct project imports |
|---|---|
| [SAAddresses](MCSPAudit/SAAddresses.lean) | [SABoundary](MCSPAudit/SABoundary.lean) |
| [SABoundary](MCSPAudit/SABoundary.lean) | [SAMain](MCSPAudit/SAMain.lean) |
| [SAChecks](MCSPAudit/SAChecks.lean) | [SAPeriod](MCSPAudit/SAPeriod.lean) |
| [SACompile](MCSPAudit/SACompile.lean) | [SASymmetry](MCSPAudit/SASymmetry.lean) |
| [SAConstruct](MCSPAudit/SAConstruct.lean) | [SASupport](MCSPAudit/SASupport.lean) |
| [SACount](MCSPAudit/SACount.lean) | [SASerialize](MCSPAudit/SASerialize.lean) |
| [SADistribution](MCSPAudit/SADistribution.lean) | [SAPlan](MCSPAudit/SAPlan.lean) |
| [SADual](MCSPAudit/SADual.lean) | [SASpace](MCSPAudit/SASpace.lean) |
| [SAEnd](MCSPAudit/SAEnd.lean) | [SATranslate](MCSPAudit/SATranslate.lean) |
| [SAFinite](MCSPAudit/SAFinite.lean) | [SAEnd](MCSPAudit/SAEnd.lean) |
| [SAFix](MCSPAudit/SAFix.lean) | [SAChecks](MCSPAudit/SAChecks.lean) |
| [SAFlip](MCSPAudit/SAFlip.lean) | [SADual](MCSPAudit/SADual.lean) |
| [SAFrequency](MCSPAudit/SAFrequency.lean) | [SAConstruct](MCSPAudit/SAConstruct.lean) |
| [SAHistory](MCSPAudit/SAHistory.lean) | [SAFrequency](MCSPAudit/SAFrequency.lean) |
| [SAInner](MCSPAudit/SAInner.lean) | [SATable](MCSPAudit/SATable.lean) |
| [SAMain](MCSPAudit/SAMain.lean) | [SADistribution](MCSPAudit/SADistribution.lean) |
| [SAMasks](MCSPAudit/SAMasks.lean) | [WSRamification](MCSPAudit/WSRamification.lean) |
| [SAPatch](MCSPAudit/SAPatch.lean) | [SAAddresses](MCSPAudit/SAAddresses.lean) |
| [SAPeriod](MCSPAudit/SAPeriod.lean) | [SAMasks](MCSPAudit/SAMasks.lean) |
| [SAPlan](MCSPAudit/SAPlan.lean) | [SACount](MCSPAudit/SACount.lean) |
| [SASerialize](MCSPAudit/SASerialize.lean) | [SAHistory](MCSPAudit/SAHistory.lean) |
| [SASpace](MCSPAudit/SASpace.lean) | [SAFix](MCSPAudit/SAFix.lean) |
| [SASupport](MCSPAudit/SASupport.lean) | [SACompile](MCSPAudit/SACompile.lean) |
| [SASymmetry](MCSPAudit/SASymmetry.lean) | [SAInner](MCSPAudit/SAInner.lean) |
| [SATable](MCSPAudit/SATable.lean) | [SAFlip](MCSPAudit/SAFlip.lean) |
| [SATranslate](MCSPAudit/SATranslate.lean) | [SAPatch](MCSPAudit/SAPatch.lean) |

## 12 · Adaptive queries and total arity

| Module | Direct project imports |
|---|---|
| [OAbove](MCSPAudit/OAbove.lean) | [OThreshold](MCSPAudit/OThreshold.lean) |
| [OAdvice](MCSPAudit/OAdvice.lean) | [OWires](MCSPAudit/OWires.lean) |
| [OBasic](MCSPAudit/OBasic.lean) | [XRandom](MCSPAudit/XRandom.lean) |
| [OBudget](MCSPAudit/OBudget.lean) | [OMargin](MCSPAudit/OMargin.lean) |
| [OCounter](MCSPAudit/OCounter.lean) | [ONand](MCSPAudit/ONand.lean), [OGain](MCSPAudit/OGain.lean) |
| [OCutoff](MCSPAudit/OCutoff.lean) | [OBudget](MCSPAudit/OBudget.lean) |
| [OForest](MCSPAudit/OForest.lean) | [OAdvice](MCSPAudit/OAdvice.lean) |
| [OFreeze](MCSPAudit/OFreeze.lean) | [OTrim](MCSPAudit/OTrim.lean), [SAFinite](MCSPAudit/SAFinite.lean) |
| [OGain](MCSPAudit/OGain.lean) | [OFreeze](MCSPAudit/OFreeze.lean), [OBudget](MCSPAudit/OBudget.lean) |
| [OLedger](MCSPAudit/OLedger.lean) | [OMeter](MCSPAudit/OMeter.lean), [OPhysical](MCSPAudit/OPhysical.lean) |
| [OMain](MCSPAudit/OMain.lean) | [OCounter](MCSPAudit/OCounter.lean), [OTransfer](MCSPAudit/OTransfer.lean) |
| [OMargin](MCSPAudit/OMargin.lean) | [OAbove](MCSPAudit/OAbove.lean) |
| [OMeter](MCSPAudit/OMeter.lean) | [OForest](MCSPAudit/OForest.lean) |
| [ONand](MCSPAudit/ONand.lean) | [OBasic](MCSPAudit/OBasic.lean) |
| [OPair](MCSPAudit/OPair.lean) | [OTie](MCSPAudit/OTie.lean) |
| [OPhysical](MCSPAudit/OPhysical.lean) | [OForest](MCSPAudit/OForest.lean) |
| [OSix](MCSPAudit/OSix.lean) | [OThree](MCSPAudit/OThree.lean) |
| [OThree](MCSPAudit/OThree.lean) | [OLedger](MCSPAudit/OLedger.lean) |
| [OThreshold](MCSPAudit/OThreshold.lean) | [OSix](MCSPAudit/OSix.lean), [OXor](MCSPAudit/OXor.lean) |
| [OTie](MCSPAudit/OTie.lean) | [OBasic](MCSPAudit/OBasic.lean) |
| [OTransfer](MCSPAudit/OTransfer.lean) | [OCutoff](MCSPAudit/OCutoff.lean) |
| [OTrim](MCSPAudit/OTrim.lean) | [OAbove](MCSPAudit/OAbove.lean) |
| [OWires](MCSPAudit/OWires.lean) | [OPair](MCSPAudit/OPair.lean) |
| [OXor](MCSPAudit/OXor.lean) | [OBasic](MCSPAudit/OBasic.lean) |

## 13 · Informative replies and affine rank

| Module | Direct project imports |
|---|---|
| [IAddress](MCSPAudit/IAddress.lean) | [ILegal](MCSPAudit/ILegal.lean) |
| [ICompile](MCSPAudit/ICompile.lean) | [ISchedule](MCSPAudit/ISchedule.lean) |
| [ICost](MCSPAudit/ICost.lean) | [IReduce](MCSPAudit/IReduce.lean) |
| [IDictionary](MCSPAudit/IDictionary.lean) | [OMain](MCSPAudit/OMain.lean) |
| [IDouble](MCSPAudit/IDouble.lean) | [ISpace](MCSPAudit/ISpace.lean), [IPolicy](MCSPAudit/IPolicy.lean) |
| [IExample](MCSPAudit/IExample.lean) | [ILocks](MCSPAudit/ILocks.lean), [IWide](MCSPAudit/IWide.lean) |
| [IForest](MCSPAudit/IForest.lean) | [IPair](MCSPAudit/IPair.lean) |
| [IInnovation](MCSPAudit/IInnovation.lean) | [IDouble](MCSPAudit/IDouble.lean) |
| [IJoint](MCSPAudit/IJoint.lean) | [IExample](MCSPAudit/IExample.lean) |
| [ILegal](MCSPAudit/ILegal.lean) | [IReduce](MCSPAudit/IReduce.lean) |
| [ILocks](MCSPAudit/ILocks.lean) | [IForest](MCSPAudit/IForest.lean) |
| [IMain](MCSPAudit/IMain.lean) | [ITests](MCSPAudit/ITests.lean) |
| [INetwork](MCSPAudit/INetwork.lean) | [ITie](MCSPAudit/ITie.lean) |
| [IPair](MCSPAudit/IPair.lean) | [INetwork](MCSPAudit/INetwork.lean) |
| [IPolicy](MCSPAudit/IPolicy.lean) | [IScan](MCSPAudit/IScan.lean) |
| [IRank](MCSPAudit/IRank.lean) | [ISchedule](MCSPAudit/ISchedule.lean) |
| [IReduce](MCSPAudit/IReduce.lean) | [ICompile](MCSPAudit/ICompile.lean) |
| [IScan](MCSPAudit/IScan.lean) | [IRank](MCSPAudit/IRank.lean) |
| [ISchedule](MCSPAudit/ISchedule.lean) | [ISupport](MCSPAudit/ISupport.lean) |
| [ISpace](MCSPAudit/ISpace.lean) | [IRank](MCSPAudit/IRank.lean) |
| [ISupport](MCSPAudit/ISupport.lean) | [IDictionary](MCSPAudit/IDictionary.lean) |
| [ITests](MCSPAudit/ITests.lean) | [IAddress](MCSPAudit/IAddress.lean), [ICost](MCSPAudit/ICost.lean), [IRank](MCSPAudit/IRank.lean) |
| [ITie](MCSPAudit/ITie.lean) | [IXor](MCSPAudit/IXor.lean) |
| [IWide](MCSPAudit/IWide.lean) | [IMain](MCSPAudit/IMain.lean), [IXor](MCSPAudit/IXor.lean) |
| [IXor](MCSPAudit/IXor.lean) | [IInnovation](MCSPAudit/IInnovation.lean) |

## 14 · Repeated replies and the XOR budget

| Module | Direct project imports |
|---|---|
| [ZBalance](MCSPAudit/ZBalance.lean) | [ZDemand](MCSPAudit/ZDemand.lean) |
| [ZDemand](MCSPAudit/ZDemand.lean) | [IJoint](MCSPAudit/IJoint.lean) |
| [ZDirect](MCSPAudit/ZDirect.lean) | [ZTests](MCSPAudit/ZTests.lean) |
| [ZExample](MCSPAudit/ZExample.lean) | [ZRare](MCSPAudit/ZRare.lean) |
| [ZFiber](MCSPAudit/ZFiber.lean) | [ZFold](MCSPAudit/ZFold.lean) |
| [ZFold](MCSPAudit/ZFold.lean) | [ZBalance](MCSPAudit/ZBalance.lean) |
| [ZGain](MCSPAudit/ZGain.lean) | [ZTrial](MCSPAudit/ZTrial.lean) |
| [ZMinimal](MCSPAudit/ZMinimal.lean) | [ZPromote](MCSPAudit/ZPromote.lean), [ZFiber](MCSPAudit/ZFiber.lean) |
| [ZPorts](MCSPAudit/ZPorts.lean) | [ZBalance](MCSPAudit/ZBalance.lean) |
| [ZPromote](MCSPAudit/ZPromote.lean) | [ZBalance](MCSPAudit/ZBalance.lean) |
| [ZRandom](MCSPAudit/ZRandom.lean) | [ZDirect](MCSPAudit/ZDirect.lean) |
| [ZRank](MCSPAudit/ZRank.lean) | [ZPromote](MCSPAudit/ZPromote.lean) |
| [ZRankMin](MCSPAudit/ZRankMin.lean) | [ZRank](MCSPAudit/ZRank.lean), [ZMinimal](MCSPAudit/ZMinimal.lean) |
| [ZRare](MCSPAudit/ZRare.lean) | [ZRandom](MCSPAudit/ZRandom.lean) |
| [ZTests](MCSPAudit/ZTests.lean) | [ZGain](MCSPAudit/ZGain.lean) |
| [ZThin](MCSPAudit/ZThin.lean) | [ZZero](MCSPAudit/ZZero.lean) |
| [ZTight](MCSPAudit/ZTight.lean) | [ZThin](MCSPAudit/ZThin.lean), [ZRankMin](MCSPAudit/ZRankMin.lean) |
| [ZTrial](MCSPAudit/ZTrial.lean) | [ZTight](MCSPAudit/ZTight.lean) |
| [ZZero](MCSPAudit/ZZero.lean) | [ZPorts](MCSPAudit/ZPorts.lean) |

## 15 · One local check per surviving AND

| Module | Direct project imports |
|---|---|
| [YBound](MCSPAudit/YBound.lean) | [YCompile](MCSPAudit/YCompile.lean) |
| [YChain](MCSPAudit/YChain.lean) | [YCorollary](MCSPAudit/YCorollary.lean) |
| [YCompile](MCSPAudit/YCompile.lean) | [YSound](MCSPAudit/YSound.lean) |
| [YCorollary](MCSPAudit/YCorollary.lean) | [YTests](MCSPAudit/YTests.lean), [YFrozen](MCSPAudit/YFrozen.lean) |
| [YFlow](MCSPAudit/YFlow.lean) | [YRule](MCSPAudit/YRule.lean) |
| [YFrozen](MCSPAudit/YFrozen.lean) | [YTrial](MCSPAudit/YTrial.lean) |
| [YGain](MCSPAudit/YGain.lean) | [YTrial](MCSPAudit/YTrial.lean) |
| [YNonlinear](MCSPAudit/YNonlinear.lean) | [YBound](MCSPAudit/YBound.lean) |
| [YPick](MCSPAudit/YPick.lean) | [YTeach](MCSPAudit/YTeach.lean) |
| [YRandom](MCSPAudit/YRandom.lean) | [YPick](MCSPAudit/YPick.lean), [YNonlinear](MCSPAudit/YNonlinear.lean) |
| [YRule](MCSPAudit/YRule.lean) | [ZExample](MCSPAudit/ZExample.lean) |
| [YSound](MCSPAudit/YSound.lean) | [YFlow](MCSPAudit/YFlow.lean) |
| [YTeach](MCSPAudit/YTeach.lean) | [ZExample](MCSPAudit/ZExample.lean) |
| [YTests](MCSPAudit/YTests.lean) | [YGain](MCSPAudit/YGain.lean) |
| [YTrial](MCSPAudit/YTrial.lean) | [YRandom](MCSPAudit/YRandom.lean) |

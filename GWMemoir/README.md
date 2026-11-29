# The polyfolds of Gromov–Witten theory

Lean formalization of H. Hofer, K. Wysocki, E. Zehnder, *Applications of Polyfold Theory I: The
Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248, no. 1179 (2017) ("the memoir"), built on the
formalization of *Polyfold and Fredholm Theory* (Springer 2021) in [`Polyfold/`](../Polyfold).
It is a separate Lean library (`lake build GWMemoir`); nothing in `Polyfold/` imports it.

Statements carry the memoir's labels (`memoir_theorem_2_46`, `memoir_lemma_5_12`, …) and are proved
from the book's Lean results. Only `propext`, `Classical.choice` and `Quot.sound` are used.

## Contents

| file | memoir | what is proved |
|---|---|---|
| `Recollections.lean` | §2.2, Prop 2.53 | the sc-calculus recollections, as abbreviations of or equivalences with the book's definitions; Lemma 2.35, Props 2.41 and 2.53 as printed |
| `RecollectionsFredholm.lean` | §2.3 | Fredholm germs and sections; Thm 2.46 as printed |
| `PolyfoldStructures.lean` | Defs 2.28–2.38 | polyfold and strong polyfold bundle structures against Defs 16.1.1 and 16.3.1 of the book |
| `FredholmSections.lean` | Ch. 4 | Defs 4.1–4.4, the abstract part of Thm 4.6, Props 4.22, 4.24, 4.26 |
| `Orientation.lean`, `OrientationHomotopy.lean` | App. 5.10 | orientations of sc-Fredholm sections in the memoir's Hilbert-space form: Defs 5.8–5.10, Lemmas 5.11–5.15, Thm 5.16, 5.17–5.26 for X without boundary |
| `Skeleton.lean` | Ch. 1, 3 | the target (Q, ω, J), nodal surfaces and stability (Defs 1.2, 1.3), stable maps (Def 1.4), the sc-scale of the model spaces; Thms 3.13 and 3.22 as named statements; Thm 3.22 gives a metrizable orbit space |
| `Groupoid.lean` | §3.1 | the groupoid of stable maps and their isomorphisms, as the groupoidal category of Definition 19.1.1 of the book |
| `Witnesses.lean` | Defs 1.1–1.4 | the sphere with its standard complex structure and holomorphic stereographic charts; the sphere with three marked points and the sphere with one node; constant stable maps into any target |
| `Reductions.lean`, `ReductionsRegularity.lean` | Thm 3.13, §3.5 | transition data from Thm 3.13; (ZHOU), effectiveness and tameness for faithful linear actions; Z is metrizable with (ZHOU) and carries a polyfold structure, given Prop 3.10, Thms 1.6, 3.13, 3.22 as named statements |
| `FilledSection.lean`, `FredholmGerm.lean` | Props 4.7–4.8 | Prop 4.8 from Props 4.7, 4.23 and 4.25, through Prop 4.26; Prop 4.8 gives the sc-Fredholm germ property (Def 3.1.11 of the book) |
| `SphereStability.lean` | Def 1.3 | the sphere with three marked points is stable: every automorphism is the identity (Liouville in a stereographic chart) |
| `NodalPair.lean` | Defs 1.2–1.4 | two spheres joined at a node, with four marked points, and a constant stable map on it; charts and tangent coordinates of disjoint unions of manifolds |
| `HalfCylinders.lean` | §2.4 | weighted Sobolev spaces on half-cylinders and finite cylinders as restrictions of the cylinder spaces of `Polyfold/Chapter1`, and their sc-structure |
| `Scales.lean` | §2.4 | the scales H^{ℓ+m,δ_m} for every offset ℓ; Thm 2.50 (1): hat gluing for fixed a is an sc-isomorphism (Thm 2.50 (2) is proved in `ScSmoothHatAll.lean`) |
| `SectionSpaces.lean` | §3.1 | the section spaces H^{3,δ₀}_c(S, u*TQ) and E_u inside a finite product of disc and neck pieces, the neck pieces in holomorphic polar coordinates (Def 1.1) |
| `LocalAddition.lean` | Def 3.6 | the exponential map read as a local addition affine in the charts; that the geodesic exponential is one is stated |
| `CauchyRiemann.lean`, `CauchyRiemannSection.lean` | §4.2 | ∂̄_J on stable maps, its naturality under isomorphisms, and the section functor it defines |
| `Bundle.lean` | Prop 3.39, Thm 1.10 | the strong polyfold bundle W → Z from the named Prop 3.39 |
| `CauchyRiemannFredholm.lean` | Thm 1.11 | from the named Props 4.7, 4.23, 4.25: ∂̄_J is an sc-Fredholm section with tame germs, its solution set the classes of J-holomorphic stable maps |
| `Fibres.lean`, `FibreRepresentation.lean`, `FibreInstance.lean` | §1.2 | the fibres of W: forms of class (2+m, δ_m) inside a finite product over an atlas (completeness and density stated); ∂̄_J of a constant map is 0; the fibre representation and its instances |
| `Evaluation.lean`, `EvaluationForms.lean` | Thm 1.12 | finite-dimensional manifolds and their products as polyfolds, smooth forms as sc-forms (closed to closed), ev : Z → Q^m (its sc-smoothness on uniformizers stated), and Thm 1.12 for closed forms on Q^m |
| `ConstantBase.lean`, `ConstantInstance.lean` | Thms 1.10, 1.11 | on the constant maps from the three-pointed sphere: the uniformizer construction, with Prop 3.10, Thms 1.6, 3.13, 3.22 proved, the polyfold structure on Z ≅ Q, and Thms 1.10 and 1.11 with the base and fibre hypotheses discharged |
| `ConstantBundle.lean`, `PullbackBounded.lean` | Thm 1.10 | the vector bundle (Def 17.7.1 of the book) over the constant maps from the three-pointed sphere, read in one atlas; the change-of-atlas bound reduced to a bounded operator on the block spaces |
| `Completeness.lean`, `CompletenessForms.lean` | §§1.2, 3.1 | the embedding H^{2,δ}(ℝ × S¹) ⊂ C⁰; completeness of the section and constraint spaces for surfaces without nodes and of the fibres of W in general; density reduced to density of the smooth points on every level |
| `ChartChange.lean`, `ChartChangeInstances.lean`, `ChartChangeDensity.lean` | §§1.2, 3.1 | v ↦ a·(v∘ψ) is bounded on H^{k,δ} for every k and commutes with the inclusions; with it, the change-of-atlas bound and density of smooth sections for constant maps on surfaces without nodes, in particular the three-pointed sphere |
| `CompletenessNodes.lean`, `SectionAtlasNodes.lean` | §3.1 | completeness of the section and constraint spaces with nodes, for every continuous map and atlas; every stable map has an atlas (instance: the sphere with one node) |
| `FormsDensity.lean` | §1.2 | the matrix of j in a disc chart is smooth; density of smooth forms for constant maps on surfaces without nodes, in particular the three-pointed sphere |
| `LinearCR.lean`, `LinearCRKernel.lean`, `LinearCRSphere.lean`, `LinearCRFredholm.lean` | §§4.3, 5.3 | the linearization of ∂̄_J at a constant map from the three-pointed sphere with constant J: a bounded operator from the section space to the fibre; its kernel is the constants (Liouville), and 0 with the constraints at the three marked points; with the elliptic estimate it has closed range, and with the vanishing of the cokernel it is Fredholm of index 2n |
| `CauchyTransform.lean`, `CokernelSphere.lean`, `CokernelSphereDense.lean`, `EllipticEstimate.lean`, `EllipticEstimateSphere.lean`, `LinearCRSphereFredholm.lean` | §4, App. 5.3 | at a constant map from the three-pointed sphere: ∂̄ξ = η solved on the Riemann sphere (Cauchy transform in each chart, glued), the range of D dense, the elliptic estimate ‖ξ‖_{H³} ≤ C(‖Dξ‖_{H²} + ‖ξ‖_{L²}); so D is Fredholm and onto, of index dim E, with no named proposition |
| `ConstraintIndex.lean` | Def 3.6, Thm 4.6 | with constraints ξ(z_l) ∈ H_l at distinct points, D is Fredholm of index dim E − Σ codim H_l; ξ = 0 at the three marked points gives index −2 dim E. The memoir's constraints sit at a stabilization set Σ whose points each complement the image of Tu(z) (Def 3.6 (4), (7)); at a constant map Tu(z) = 0, so Σ = ∅ and the index is dim E, as in Thm 4.6 at genus 0 with A = 0 |
| `LinearModel.lean`, `LinearModelFredholm.lean` | Props 4.7, 4.8, 4.23, 4.25 | for a section of the local bundle given by a linear sc-operator T: Prop 4.25 always, Prop 4.7 when T is regularizing, Props 4.23 and 4.8 when T is sc-Fredholm. Instance: at a constant map from the three-pointed sphere into a linear target with constant J, ∂̄_J(q+ξ) = Dξ on the base H^{3,δ₀}, D is an sc-operator on the levels H^{3+n,δ_n} → H^{2+n,δ_n}, Fredholm on level 0, and Prop 4.25 holds; given elliptic regularity from each level to the next (`LevelRegularity`, named), D is sc-Fredholm, Props 4.7, 4.23, 4.8 hold and ∂̄_J is an sc-Fredholm germ at u. The data exist on ℝ² with its standard J |
| `LevelRegularityEstimate.lean`, `LevelRegularityDense.lean`, `LevelRegularitySphere.lean` | Props 4.7, 4.8, 4.23 | at the same constant map: the elliptic estimate and dense range on every level, so D is onto H^{3+m,δ_m} → H^{2+m,δ_m} for each m and `LevelRegularity` holds (for 0 < δ₀); hence D is sc-Fredholm, Props 4.7, 4.23, 4.8 hold and ∂̄_J is an sc-Fredholm germ at u, with no named proposition |
| `NeckEstimate.lean` | §4.3, Prop 4.15 | on the cylinder ℝ × S¹ with weight δ, for 0 < δ < 2π and J² = −1: ‖r‖_{H^{m+1,δ}} ≤ C‖(∂_s + J∂_t) r‖_{H^{m,δ}} on n-tuples, for every m, with no lower-order term; also for tuples vanishing for s ≤ 0. The constant comes from the gap min(δ, 2π − δ) on circles; instance δ = π |
| `CokernelNodesNeck.lean`, `CokernelNodes.lean` | §3.1 p. 66, §4 | at a constant map from two spheres joined at a node: a section smooth near the node lies in H^{3,δ₀}_c for 0 ≤ δ₀ < 2π, by the decay O(e^{−2πs}) in the polar chart; ∂̄ξ = η is solvable in H^{3,δ₀}_c, one sphere at a time with the constants matched at the node. For δ₀ ≥ 2π the smooth section c + χ·z·e has no representative in the blocks |
| `LinearCRNodes.lean`, `LinearCRNodesKernel.lean`, `LinearCRNodesOp.lean`, `LinearCRNodesOpNeck.lean`, `GlueDataNodes.lean` | Prop 4.23 at a = 0 | at a constant map from two spheres joined at a node: a section whose ∂̄-form has representative 0 is holomorphic off the node on each sphere, hence constant, and matching at the node gives one constant, so the kernel is E. With gluing data `GlueDataN` (a partition of unity over the disc and neck charts with the chart changes between them), `LinearCRNodesOp.lean` and `LinearCRNodesOpNeck.lean` build the bounded operator D with its neck rows ½(∂_s + J∂_t), show that it represents ∂̄ on the polar charts, and give ker D ≅ E. `GlueDataNodes.lean`: such gluing data exist on an atlas whose node map is injective and whose closed discs miss the nodes (`exists_glueDataN`), so ker D ≅ E holds with no hypothesis (`exists_linCRN_ker_equiv`) |
| `LinearCRNodesEstimate.lean` | §4, App. 5.3 | at the same constant map, for 0 < δ₀ < 2π: the elliptic estimate ‖ξ‖ ≤ C(‖Dξ‖ + ‖Kξ‖) with K compact, from the disc estimates on each sphere and the neck estimate; so D has closed range, and if its range is dense it is Fredholm and onto, of index dim E |
| `LinearCRNodesDenseGeo.lean`, `LinearCRNodesDenseCoef.lean`, `LinearCRNodesDenseOp.lean`, `LinearCRNodesDenseRep.lean`, `LinearCRNodesDense.lean` | §4, App. 5.3 | the dense range of D at the same constant map, for 0 < δ₀ < 2π: the change of charts Φ on the fibre blocks represents the glued form and is the identity on the fibre, so smooth forms are dense and each is hit by D. The input `NeckTestForms` (forms on the necks with prescribed test-function representatives whose glued anti-linear part is smooth in the sphere charts) is proved in `NeckTestForms.lean`, and the atlas carrying the hypotheses exists (`exists_glueAtlas_twoSpheres`) |
| `NeckTestForms.lean` | Prop 4.23 at a = 0, Thm 4.6 | **at a constant map from two spheres joined at a node, for 0 < δ₀ < 2π, D is Fredholm and onto, of index dim E, with kernel the constants** (`linCRN_isFredholm_twoSpheres_uncond`), with no named proposition. Thm 4.6 at genus 0, A = 0 counts dim E + 2; the 2 is the gluing parameter a, on which the section is flat at a constant map |
| `LevelsNodesOp.lean`, `LevelsNodesEstimate.lean`, `LevelsNodesDense.lean`, `LevelsNodesOnto.lean`, `LevelsNodesFredholm.lean` | Props 4.7, 4.8, 4.23, 4.25 | at the same constant map, for weights 0 < δ₀ < δ₁ < … < 2π: D is an sc-operator on the levels H^{3+m,δ_m}_c → H^{2+m,δ_m}, the estimate and dense range hold on every level, D is onto on every level and regular from level to level, so D is sc-Fredholm, Props 4.7, 4.23, 4.25, 4.8 hold and ∂̄_J is an sc-Fredholm germ at u (`twoSpheres_levels_uncond`), with no named proposition; witness δ_m = π − 1/(m+2) |
| `NodeWeightBound.lean` | §3.1 p. 49, §4 | at the same constant map, for E ≠ 0 and δ₀ > 0: D is onto exactly when δ₀ < 2π (`linCRN_surjective_iff_twoSpheres`). For δ₀ ≥ 2π the form ∂̄(χ·z·e) lies in the fibre but not in the range of D |
| `GlueFilledFibre.lean`, `GlueFilledReflect.lean`, `GlueFilledOps.lean`, `GlueFilledK.lean`, `GlueFilled.lean`, `GlueEquationsLeibniz.lean`, `GlueEquations.lean` | (4.4)–(4.6), (4.18) | near the same constant map, for a gluing parameter 0 < |a| < a₀: the linearized filled section is D_a = hatScale_a ∘ (D + K_a), where K_a, the commutator of ∂̄ with gluing, is supported in |s − R/2| ≤ 1 and raises the level; D_a is sc-Fredholm of index dim E, Fredholm of that index on every level, with the constants in its kernel (`filledOp_isScFredholm`). The printed form of (4.18), ⊕̂_a ξ = ½(∂_s + J₀∂_t)⊕_a(h) and ⊖̂_a ξ = (∂_s + J₀∂_t)⊖_a(h) for ξ = D_a h on (1, R − 1) × S¹, follows from D = ½∂̄ on the far necks and the Leibniz rule for ⊕_a, ⊖_a (`GlueEquationsLeibniz.lean`, `GlueEquations.lean`). The factor ½ on pp. 103, 117 is taken as printed, and ⊕̂_a(h⁺, h⁻) on p. 117 is read as ⊕_a |
| `GluingUniform.lean`, `GluingUniformEst.lean`, `GluingUniformPi.lean`, `GluingUniformConst.lean` | §4.3, Props 4.13, 4.14 | the centred norms (4.7), (4.8); Props 4.13, 4.14 with constants independent of a for 0 < |a| < 1/2; ‖π_a‖ and ‖π̂_a‖ bounded independently of a (π_a for δ_m > 0) |
| `ScSmoothHatShift.lean`, `ScSmoothHat.lean`, `ScSmoothHatDecay.lean`, `ScSmoothHatOne.lean`, `ScSmoothHatTwoShift.lean`, `ScSmoothHatTwoDeriv.lean`, `ScSmoothHatTwo.lean`, `ScSmoothHatAllFam.lean`, `ScSmoothHatAllCoef.lean`, `ScSmoothHatAllTerm.lean`, `ScSmoothHatAllTermD.lean`, `ScSmoothHatAllBase.lean`, `ScSmoothHatAll.lean` | Thm 2.50 (2) | **the sc-smoothness of (a, ξ) ↦ π̂_a ξ on B_{1/2} ⊕ F (the memoir refers to [28]), with no hypothesis, for every cut-off and every offset ℓ** (`memoir_theorem_2_50_two`, `isScSmooth_piHatSc`). Along the way: it is sc⁰, at a = 0 and at a ≠ 0 (`memoir_theorem_2_50_two_isSc0`); the level loss ‖π̂_a ξ − ξ‖_m ≤ e^{−(δ_{m+1}−δ_m)(R/2−1)}‖ξ‖_{m+1}, which is O(\|a\|²) for the exponential gluing profile; the derivative at (0, ξ) is (b, η) ↦ η. With the explicit derivative family `piHatDer`, π̂ is sc¹ with no named hypothesis (`ScSmoothHatTwoShift.lean`, `ScSmoothHatTwoDeriv.lean`, `ScSmoothHatTwo.lean`; `memoir_theorem_2_50_two_sc1`, and `isSc1_piHatSc` for every ℓ); the tangent maps stay in a class of operators built from π̂-type maps, shifts and cut-offs depending smoothly on (R, ϑ), which gives every order |
| `ScSmoothGlue249Trace.lean`, `ScSmoothGlue249Rank.lean`, `ScSmoothGlue249Base.lean`, `ScSmoothGlue249.lean` | Thm 2.49 (2) (p. 49) | the sc-smoothness of (a, h) ↦ π_a h on B_{1/2} ⊕ E, for weights 0 < δ_0 < δ_1 < ⋯ as in the memoir (`memoir_theorem_2_49_two`), so (π, E, B_{1/2}) is an sc-smooth splicing. π_a is the hat projection plus a rank-one term built from traces, treated as for Thm 2.50 (2) |
| `LocalAdditionDiffeo.lean`, `ComplexTransport.lean` | Def 3.6, Prop 3.39, pp. 90–96 | toward nonconstant maps: from a local addition ex on Q, (π, ex) is a local diffeomorphism at the zero section, injective near it over compacts with image a neighbourhood of the diagonal, with a uniform radius (in a chart, and on Q = E); the transport Γ = ½(T − JTJ) built from d(ex_p) intertwines J and is the identity at 0, smooth on Q = E. Witness: a compatible almost complex structure on ℝ⁴ that is nonconstant with nonzero Nijenhuis tensor. A local addition affine in a given chart on a general Q is not yet built |
| `SobolevAlgebra.lean`, `SobolevAlgebraH.lean`, `SobolevAlgebraComp.lean`, `SobolevAlgebraCompH.lean` | Thm 5.7 (p. 164); inputs to Lemmas 3.32–3.34 | on the weighted cylinder spaces: H^{k,δ} embeds into weighted C^{k−2} with a bound; the product H^{m,δ} · H^{k,σ} ⊂ H^{k,δ+σ} for m ≥ 3 (`memoir_theorem_5_7`); for k ≥ 3 and a smooth scalar G with G(0) = 0, u ↦ G∘u is bounded, continuous and Lipschitz on balls. Not yet: k = 2, vector-valued or z-dependent G |
| `SobolevCompC1.lean`, `SobolevCompC1Sc.lean`, `SobolevCompC1Witness.lean` | Thm 5.7; inputs to Lemmas 3.32–3.34 | for k ≥ 3, δ ≥ 0 and a smooth scalar G with G(0) = 0, u ↦ G∘u is Fréchet differentiable on H^{k,δ} with derivative h ↦ (G'∘u)·h, and C^∞ (`hasFDerivAt_compH`, `contDiff_compH`); it is sc¹ on the scale H^{ℓ+m,δ_m}, ℓ ≥ 3 (`isSc1_compH`). Witnesses: the entries of the transport inverse on ℝ⁴ (`isSc1_compH_ncG`). Not yet: sc^k for k ≥ 2 |
| `VarCoeffCR.lean`, `VarCoeffCRFredholm.lean` | §4.3, Prop 4.23 (1), (3) | Cauchy–Riemann operators with variable coefficients on the three-pointed sphere: D = C∂̄_J + A, with J = C⁻¹J₀C globally conjugate to a constant J₀ and A of order zero. By conjugation D = D₀ ∘ M_C plus an sc⁺ operator, so D is sc-Fredholm of index dim E, Fredholm on every level and regular from level to level (`varCR_isScFredholm`, `varCR_isRegularizing`); D represents C∂̄_J + A on smooth sections. Witness: the non-integrable structure on ℝ⁴, index 4 (`varCR_jR4`) |
| `NonconstSection.lean`, `NonconstProps.lean` | Prop 4.23 (1), (4.29), Thm 4.6 | The section f(η) = Γ(η,0)⁻¹∂̄_J(η) on the three-pointed sphere with Q = ℝ⁴ and the non-integrable J, centred at u ≡ 0. At every smooth η its derivative is C∂̄_{J(η)} + Z_η (`hasDerivAt_ncF`), sc-Fredholm of index 4 and regularizing, with index independent of η (`memoir_proposition_4_23_1_nonconst`); Props 4.7, 4.23, 4.25 and 4.8 for this linear model (`memoir_proposition_4_*_nonconst_lin`). Witness along a map where J(w(y)) is not constant (`nonconst_witness`). sc-smoothness of f is in the rows below |
| `NonconstBlockRec.lean`, `NonconstBlock.lean`, `NonconstBlockSc1.lean` | Prop 4.23, (4.29) | the nonlinear section f = Γ⁻¹∂̄_J of the row above on the block spaces of the section atlas: a block map that represents f at every continuous (3, δ₀) section (`ncBlock_isFormRep`), keeps levels, is sc⁰ with F(0) = 0, and is sc¹ (`ncBlock_isSc1`). Witness: an atlas and gluing data exist, with δ_n = n + 1 and J not constant along the chosen map (`ncBlock_witness`). sc-smoothness and the derivative are in the next row |
| `NonconstFullRep.lean`, `NonconstFullDense.lean`, `NonconstFullSmooth.lean`, `NonconstFullProps.lean`, `NonconstFullCond.lean`, `NonconstFullWitness.lean` | Props 4.7, 4.8, 4.23, 4.25 | for the nonlinear f of the rows above: f is sc-smooth (`ncFull_isScSmooth`), and at the blocks of a smooth η its derivative is D₃f(η), sc-Fredholm of index 4 and regularizing (`ncFull_DLn_eq`, `ncFull_derivOpAt_isScFredholm`); smooth sections are dense in H^{3,δ₀}_c. Prop 4.25 in memoir form (`memoir_proposition_4_25_nonconst`); Prop 4.7 for f with the regularizing clause at smooth points; Prop 4.23 (1), (2) at smooth points. Props 4.23 (3) and 4.8 in memoir form follow from one named proposition, `NcFullSmoothPts` (every point on all levels is the blocks of a smooth section; `memoir_proposition_4_23_nonconst_of`, `memoir_proposition_4_8_nonconst_of`). Witness: `ncFull_witness` |
| `GlueProp423Lin.lean`, `GlueProp423Comp.lean`, `GlueProp423.lean`, `GlueThetaReduction.lean`, `GlueThetaSmooth.lean`, `GlueCompactZeroAbs.lean`, `GlueCompactZero.lean`, `GlueCompactZeroConv.lean` | Props 4.7, 4.8, 4.11, 4.23, 4.25 | near the constant map from two spheres joined at a node, in the coordinates (a, η): the filled section f(a, η) = D_a η (D at a = 0); Props 4.7, 4.11, 4.23, 4.25 and 4.8 for it, with bullet (3) of Prop 4.23 proved at every a₀ ≠ 0. Its two inputs, `GlueKScSmooth` (sc-smoothness in (a, η) of the cut-off terms K_a) and `GlueCompactZero` (bullet (3) at a₀ = 0, which the memoir obtains from Prop 5.5, pp. 152–159), are proved in the rows below. The third input, `GlueThetaScSmooth` ((a, ξ) ↦ (1 − π̂_a)ξ on the node pair), follows from Thm 2.50 (2) (`glueTheta_of_memoirTheorem250Two`), and `GlueThetaSmooth.lean` restates the results without it (`glueThetaScSmooth_std`, the `*_glue_K` theorems). `GlueCompactZeroAbs.lean`, `GlueCompactZero.lean`, `GlueCompactZeroConv.lean` prove the closing argument of Prop 5.5 abstractly and show that `GlueCompactZero` is equivalent to one uniform estimate, `GlueKEstimate`: ‖K_a h‖ ≤ C‖Dh + K_a h‖ on every level for small a ≠ 0 (`glueKEstimate_iff_compactZero`); the estimate itself is not yet formalized |
| `GlueKEstimateAbs.lean`, `GlueKEstimateCut.lean`, `GlueKEstimateAnti.lean`, `GlueKEstimateAntiW.lean`, `GlueKEstimateAntiLvl.lean`, `GlueKEstimate.lean` | Prop 5.5 (pp. 152–159), with (4.18), Props 4.14–4.16 | the anti-glued part of the uniform estimate on every level: ‖⊖_a-part of x‖ ≤ C e^{−δ_m R/2}‖(D + K_a)x‖ for R ≥ 4 (`glKE_anti_bound`). `GlueCompactZero`, and with it `GlueKEstimate`, follows from the estimate on the glued part, `GlueKGlued` (`glueCompactZero_of_glued`) |
| `GlueKScSmoothTerm.lean`, `GlueKScSmoothTermD.lean`, `GlueKScSmoothZero.lean`, `GlueKScSmoothLoc.lean`, `GlueKScSmoothConj.lean`, `GlueKScSmoothTerms.lean`, `GlueKScSmoothModel.lean`, `GlueKScSmoothSum.lean`, `GlueKScSmoothB.lean`, `GlueKScSmoothMain.lean` | Props 4.7, 4.8, 4.11, 4.23, 4.25, with (4.18) | at the nodal constant map, the cut-off terms K_a are sc-smooth in (a, η) on {|a| < a₀} and sc⁰ into F¹ for a ≠ 0, so `GlueKScSmooth` holds (`glueKScSmooth_std`). With this, Props 4.7, 4.11 and 4.25 hold there without named inputs |
| `GlueKGluedT.lean`, `GlueKGluedAlg.lean`, `GlueKGluedV.lean`, `GlueKGluedBlk.lean`, `GlueKGluedEq.lean`, `GlueKGlued.lean`, `GlueNodalProps.lean` | Prop 5.5 (pp. 152–159), with (4.18) and Prop 4.16; Props 4.8, 4.23 | the estimate on the glued part: ‖K_a x‖ ≤ C(‖(D + K_a)x‖ + e^{δ_m R/2}‖⊖_a-part of x‖) + C′e^{−κR}‖x‖ with κ = (δ_{m+1} − δ_m)/2 (`glueKGlued`), so `GlueKEstimate` and `GlueCompactZero` hold (`glueKEstimate_uncond`, `glueCompactZero_uncond`). With the rows above, Props 4.7, 4.8, 4.11, 4.23 and 4.25 hold near the nodal constant map without named inputs (`memoir_proposition_4_23_glue_std`, `memoir_proposition_4_8_glue_std`) |
| `NeckModelsSolve.lean`, `NeckModels.lean`, `NeckNegTests.lean`, `NeckNegTuple.lean`, `NeckNegWeight.lean`, `NeckNegSpaces.lean`, `NeckNegOnto.lean`, `NeckNegModes.lean`, `NeckNegFull.lean` | Props 4.15, 4.16, p. 170 | the models on ℝ × S¹ behind Props 4.15 and 4.16, after the translation by R/2 of p. 170, so free of a: ∂̄ is an isomorphism H_c^{m+1,δ} → H^{m,δ} for 0 < δ < 2π (`memoir_proposition_4_15`); on the growing spaces, conjugated by e^{δh} to L = ∂_s + J∂_t + a on H^m, ∂̄ is onto with kernel the constants and the centred estimate (4.9) holds on every level, for 0 < δ < π (`memoir_proposition_4_16`), and for the memoir's full range 0 < δ < 2π by a mode-by-mode estimate (`NeckNegModes.lean`, `NeckNegFull.lean`, `memoir_proposition_4_16_full`). The surjectivity p. 170 calls known is proved here. Not yet: the normed identification H^{m,−δ} ≅ H^m (only the pointwise identity ∂̄(e^{δh}v) = e^{δh}Lv), and (4.9) on Z_a* with a constant independent of a |
| `Invariants.lean` | Thm 1.12 | with Gromov compactness, the index and an orientation (named), an admissible perturbation exists and ∫ ev*τ over its solution set depends neither on the perturbation nor on τ up to an exact form |
| `Gluing.lean`, `GluingLemma248.lean`, `GluingSplicing.lean`, `NeckOperators.lean`, `GluingLevels.lean`, `GluingIso.lean` | §2.4 | gluing, anti-gluing and hat gluing; Lemma 2.48 and (2.6)–(2.12); Thm 2.49 (1): for fixed a, the total gluing map is an sc-isomorphism on every level; the projections π_a; Prop 2.51 |

## Readings and comparisons with the book

- **Thm 2.46.** The book's Theorem 3.1.22 assumes d_X ≡ 0; the memoir does not. The memoir's basic
  germs (Def 2.43) have no quadrant factor, and the conjugating isomorphism keeps the degeneracy index
  at 0, so every point carrying a Fredholm germ has d_X = 0: the theorem holds as printed.
- **Def 2.44.** The filler is taken after subtracting the sc⁺-germ (Def 3.1.11 of the book: before). A
  memoir germ is a tame germ of the book (through Prop 2.42).
- **Def 2.22.** Read literally, condition (2) gives tameness condition (2) of Def 2.5.2; for C = E the
  local models are the sc-retracts.
- **Defs 2.29 and 2.38.** The memoir's structures do not ask for (ZHOU) or the local regularity of Def
  8.4.2. Paracompactness of the orbit space follows from that of Z; (ZHOU) does not follow (ℤˣ acting on
  the space of Appendix 7.6.3 of the book). Equivalence through a third structure agrees with the book's
  generalized isomorphisms.
- **Def 2.37 (3).** The side condition s(t) = p(e) is read as s(g) = p(e), under which μ(g, e) is defined.
- **Def 4.4.** "Proper" (compact solution set) agrees with Def 16.6.3 for Fredholm sections (Thm 16.6.4).
- **Prop 4.26.** In (3), x is taken on level m+1 and small on level m, as in Thm 3.7.1 of the book.
- **Lemma 5.12.** With orthogonal projections, as in the memoir, the common lower bound exists; with
  the book's bounded projections (Lemma 6.4.9) it need not.
- **Def 5.9.** The memoir's construction with D* and d*∘γ corresponds to the book's (6.4) under ι.
- **Lemma 5.24.** For X without boundary it follows from Thm 6.6.13 of the book, with tame germ data
  for f and bump functions.
- **Thm 3.13 ⇒ transition data.** The reduction uses two properties of the uniformizers, which the
  construction of §3 is to supply: the core-smoothness class is closed under the group action, inverses
  and composition, and each object maps to finitely many uniformizers (the locally finite refinement of
  §3.5). Prop 3.10, the existence of good uniformizers at every object, is a hypothesis of the final
  statement: without it the conclusions of Thms 3.13 and 3.22 would hold for an empty family.
- **Gluing (§2.4).** The spaces on half-cylinders and on the finite cylinders Z_a are taken as
  restrictions of the cylinder spaces; the equivalence with the intrinsic norms is not formalized. The
  gluing parameters range over B_{1/2}, and only R ≥ 2 is used. The average [h]_R is read as the trace
  ∫_{S¹} h(R, t) dt. In the display before (2.11), the shifted term h⁻(s − R, t − R) is read with second
  argument t − ϑ. Prop 2.51 is read in a chart flat on ‖ψ‖ < 2.
- **Thm 2.50.** The domain printed as E is read as F.
- **The exponential map (Def 3.6).** Read as a local addition affine in the charts ψ_w, a wider class
  than geodesic exponentials; as we read the proof of Thm 3.13, the exponential map enters only through
  properties this reading keeps.
- **Components (Thm 1.12).** A component is a full subcategory of stable maps closed under isomorphism;
  a class A enters through its energy ω(A).
- **Fibres of W.** A fibre element of W is a form along u, and the Banach fibre sees it through its
  local representatives. A form that is nonzero at a single point has zero representatives, so the
  fibre map is injective only on continuous forms (`not_factor_of_injOn_fibreElements`);
  `FibreRepresentation` asks for exactly that, and Thm 1.11 uses that ∂̄_J u is continuous.
- **How Thms 1.10–1.12 are reached.** The bundle W → Z is taken in the form of Chapter 17.7 of the book
  (Prop 3.39 stated there). The fibre hypotheses of Thm 1.11 hold on the constant maps from the sphere
  with three marked points with no named proposition (`memoir_theorem_1_11_fibre_nonvacuous`), and on
  stable maps without nodes given the change-of-coordinates bound `AllPullbackBounded`. On the constant
  maps from that sphere the uniformizer construction (Def 19.1.3 of the book) is built and every named
  proposition of the base is proved (`ConstantBase.lean`). That piece has no nodes and no gluing, so it
  checks how the statements fit together, not the memoir's analysis; and Props 4.7, 4.23, 4.25 have no
  instance on it as we read them, because its base is finite-dimensional while the fibres are not. They
  have one on the base H^{3,δ₀} at a constant map into a linear target (`LinearModelFredholm.lean`,
  `LevelRegularitySphere.lean`), with no named proposition; there is no gluing and no moduli of the
  domain in that case. For
  the GW data near nonconstant maps, the uniformizer construction and the vector bundle structure (Def
  17.7.1) are not yet instantiated; Thms 1.10–1.12 are proved for every instance of them.
- **The weights.** The bound 0 < δ_m < 2π, printed on p. 49 "for all m ≥ 1", is read for m ≥ 0, as on
  pp. 58 and 104: for δ₀ ≥ 2π a smooth section near a node is not of class (3, δ₀)
  (`not_mem_sectionSpace_of_two_pi_le`), and D at a constant map is not onto
  (`linCRN_surjective_iff_twoSpheres`).
- **The norms of §4.3.** In the G^a_m norm (p. 108) the factor e^{δ_m R} is read in front of both
  terms, as in its use on p. 172, (5.51); with the factor on the Z_a term only, the upper bounds of
  Props 4.13, 4.14 hold and the lower bounds do not hold as we read it (`GluingUniformEst.lean`). The
  index m + 2 there is read as m + 3, the level being H^{3+m}.

## Not yet formalized

The analysis is done at constant maps from the three-pointed sphere and from two spheres joined at a
node, and near the latter for a gluing parameter a ≠ 0 (rows above). Not yet formalized:

- **Gluing.** Thms 2.55, 2.57; near the nodal constant map, the normed spaces H^{m,−δ}, and the retraction and uniformizer with a.
- **Nonconstant maps.** `NcFullSmoothPts` and the regularizing clause of Prop 4.7 for the nonlinear
  section in the model on ℝ⁴; the nonlinear ∂̄_J and the section spaces at nonconstant u beyond that model (local additions, the complex transport,
  the Sobolev algebra, variable-coefficient Cauchy–Riemann operators and the linearizations at a
  nonconstant J are in place); Lemma 5.20 beyond a single chart, Defs
  5.25 and 5.27–5.32.
- **Classical inputs**, stated as named propositions: Deligne–Mumford spaces and good uniformizing
  families (Thms 1.6, 3.13, Prop 3.10), Gromov compactness (Thm 3.22), the index theorem at general u
  (Thm 4.6), orientations (Appendices 5.10, 5.11 after Lemma 5.37), and the results resting on them
  (Thms 1.10–1.12).

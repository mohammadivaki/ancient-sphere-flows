# Formalization of `doi:10.2422/2036-2145.202105_006`

> **Version formalized** · The [journal article](https://journals.sns.it/index.php/annaliscienze/article/view/5852) (2024), pp. 53–76. Numbering and page references follow this edition.

Lean 4 (`v4.37.0`) formalization of *On the classification of ancient solutions to curvature flows on the sphere* by Paul Bryan, Mohammad N. Ivaki and Julian Scheuer.

[Architecture](#architecture) · [Source Correspondence](#source-correspondence) · [Formalization Notes](#formalization-notes) · [Build and Verification](#build-and-verification)

## Source & Attribution

- **Title** · *On the classification of ancient solutions to curvature flows on the sphere*
- **Authors** · Paul Bryan, Mohammad N. Ivaki and Julian Scheuer
- **Source** · *Ann. Sc. Norm. Super. Pisa Cl. Sci.* (5) **25** (2024), no. 1, 53–76 · [DOI 10.2422/2036-2145.202105_006](https://doi.org/10.2422/2036-2145.202105_006)
- **Adaptation** · The Lean proofs and documentation were prepared with AI assistance. Proposition 3.4 uses [Harnack inequalities for curvature flows](https://github.com/mohammadivaki/harnack-curvature-flows/tree/355326c0544f19557b5ee2a9c4b41928b8fc2200).
- **Formalization license** · The project has no repository-wide license. Dependencies have their own licenses.

## Architecture

Let $T_S$ be the lifespan of the maximal strictly convex spherical solution. A solution on $(-T_S,0)$ is called quasi-ancient. The static equator is also included.

- [**Theorem 1.2**](AncientSphere/SmoothConvex.lean) · A smooth, convex, quasi-ancient solution with

  <div align="center">

  $\displaystyle \limsup_{t\to -T_S}\max_{M_t}H\lt \infty$

  </div>

  is a flow of geodesic spheres, provided the solution is strictly convex or the speed is $C^1$ on the closed positive cone.
- [**Theorem 4.1**](AncientSphere/SmoothPinching.lean) · For $n\geq 2$ and a strictly increasing, one-homogeneous speed, the classification of strictly convex ancient solutions holds without the backward curvature bound if the speed is convex, or if it is concave and $H\leq cF$.
- [**Theorem 4.4**](AncientSphere/CurveConvex.lean) · A convex ancient solution of curve shortening on the sphere is a family of shrinking geodesic circles or a stationary equator.

## Source Correspondence

[AncientSphere.lean](AncientSphere.lean) imports the project. The declarations belong to the namespace `AncientSphere`.

<details>
<summary>Statements and proofs</summary>

- **§1** · In [Assumption 1.1](AncientSphere/Assumptions.lean) we deduce monotonicity on the closed cone from (iii) and continuity. In [Theorem 1.2](AncientSphere/SmoothConvex.lean), we take the upper limit on the interval of the maximal spherical solution. Its finiteness is equivalent to a uniform bound on the mean curvature for all sufficiently early times.
- **§2** · [Lemma 2.1](AncientSphere/TensorEvolution.lean) follows by [normal variation](AncientSphere/Variation.lean) and [commutation of derivatives](AncientSphere/Evolution.lean). For (2.4) and (2.5), we differentiate the [polar immersion](AncientSphere/Curvature.lean) and use the [normal velocity](AncientSphere/Motion.lean).
- **§3** · In [Lemma 3.1](AncientSphere/SphericalSolution.lean) we integrate the [evolution inequalities](AncientSphere/Lifespan.lean) for $f^{1-p}$ in (i) and the radial equation in (ii). In [Lemma 3.2](AncientSphere/SmoothLifespan.lean) we work on the given time interval. We enclose a non-equatorial slice in a smaller cap and apply [avoidance](AncientSphere/Barrier.lean). In [Proposition 3.4](AncientSphere/Proposition34.lean) we obtain the estimate of [9, Theorem 1] from Theorem 1.7 of the Harnack library on [translated intervals](AncientSphere/HarnackSphere.lean) and send the initial time to $-\infty$.
- **§4** · For [Theorem 4.1](AncientSphere/SmoothPinching.lean) we [normalize the speed](AncientSphere/TimeChange.lean) by a constant change of time and apply the maximum principle to the [Weingarten map divided by the speed](AncientSphere/Pinching.lean). Letting the initial time tend to $-\infty$ yields (4.2). By (4.1) and (4.2), the hypersurface is umbilic. In [Remark 4.3](AncientSphere/SmoothStrict.lean) differentiability at the origin and homogeneity yield $F=H$ after normalization. Thus the speed extends smoothly to the boundary of the cone. We then apply the [strong maximum principle](AncientSphere/Strict.lean) to the speed and use [(2.1) at a zero minimum of the smallest principal curvature](AncientSphere/StrictPositive.lean). For [Theorem 4.4](AncientSphere/CurveConvex.lean) we [differentiate the quantity](AncientSphere/Curve.lean) $q$ and use the Cauchy–Schwarz inequality, the backward limit, Gauss–Bonnet and spherical isoperimetry.
- **§5** · In [Lemma 5.2(1)](AncientSphere/SmoothLimit.lean) we [project stereographically](AncientSphere/Projection.lean) from the antipode of an interior point. We prove [strict convexity and a uniform bound on the Euclidean second fundamental form](AncientSphere/ProjectedCurvature.lean), apply [Blaschke’s rolling theorem](AncientSphere/Blaschke.lean) and [pull the balls back](AncientSphere/ReturnSphere.lean) to the sphere. The [same radius](AncientSphere/RollingRadius.lean) works at every point and the boundary of each ball meets the hypersurface only at the point of tangency. The [uniform graph estimates](AncientSphere/Estimates.lean) in Lemma 5.2(2) and monotonicity yield [Corollary 5.3](AncientSphere/AtlasConvergence.lean) by compactness. In [Theorem 5.4](AncientSphere/SmoothLimit.lean), [uniform convergence](AncientSphere/LimitGraph.lean) determines the contact points of the closed backward union. We pass the interior sphere condition to the limit, apply [Theorem 5.1](AncientSphere/Rigidity.lean) and exclude the smaller cap by avoidance.
- **§6** · In [Definition 6.2](AncientSphere/OneSided.lean) we compare the two heights on the common projection. For [Lemma 6.3](AncientSphere/StarShaped.lean) we use the two parallel spheres as barriers. [Proposition 6.4](AncientSphere/Proposition64.lean) starts one-sided reflection at a time depending on the inclination. In [Lemma 6.5](AncientSphere/ReflectionC1.lean) we assume $C^1$ convergence to the equator and introduce the first height variable $z$ in [the form](AncientSphere/MixedForm.lean) $A$. We prove (6.2) for $0\lt z_1\lt z_2\leq u\lt \pi$. In [(6.3)](AncientSphere/HeightDerivative.lean) we choose $\lambda$ strictly larger than the supremum of $\partial_z\Phi$ over $x,t$ and

  <div align="center">

  $\displaystyle z\in Q(x,t)=[\pi/4,u(x,t)].$

  </div>

  At a repeated principal curvature the corresponding partial derivatives of $F$ agree by symmetry. This allows us to [differentiate the symmetric function](AncientSphere/SpectralDerivative.lean) using [traces of powers](AncientSphere/MixedSpectrum.lean). In case (ii) the left derivative suffices at $z=u$. By [(6.4)](AncientSphere/HeightInterval.lean) we may apply the [mean value theorem](AncientSphere/HeightMeanValue.lean) on $[w,u]$. At a positive maximum of $e^{-\lambda t}(u-w)$ this yields a [contradiction](AncientSphere/Comparison.lean). In the [proof of Theorem 1.2](AncientSphere/Classification.lean) we let the inclination tend to zero, use [reflection in both directions](AncientSphere/Symmetry.lean) and [continue the symmetry](AncientSphere/Continue.lean) throughout the interval of existence. For this last step we may replace $\pi/4$ by a smaller positive lower bound for $w$.
- **§7** · [Examples 7.1 and 7.2](AncientSphere/ExamplesEquations.lean) use inverse gnomonic images of the Angenent ovals and of ellipses moving by the affine normal flow. We prove [curvature blow-up near the two vertices of the limiting lune](AncientSphere/ExamplesBlowup.lean) and [uniform convergence to the equator in the second example](AncientSphere/ExamplesGeometry.lean). In [Hausdorff distance](AncientSphere/ExamplesLimit.lean) the curves converge to the boundary of the lune and to the equator, respectively.

</details>

<details>
<summary>Geometric data</summary>

For Theorems 1.2 and 4.1 and Remark 4.3 we use [smooth local coordinates](AncientSphere/LocalChart.lean) on a compact parameter space. Each slice parametrizes the boundary of a [spherical convex body](AncientSphere/ConvexBoundary.lean). We represent the body by the cone over it. In these coordinates the normal points inwards and the velocity is $F$ times this normal.

- **Theorem 1.2** · We derive the supporting hemispheres, [local defining functions](AncientSphere/ChartDefining.lean), [principal coordinates](AncientSphere/PrincipalData.lean) and [continuity of the ordered principal curvatures](AncientSphere/FrameContinuity.lean). We then construct the [polar charts](AncientSphere/Charts.lean) and [identify the principal curvatures](AncientSphere/PolarSpectrum.lean) in these charts.
- **Proposition 3.4** · For a [smooth strictly convex ancient immersion](AncientSphere/HarnackImmersion.lean) with outward unit normal, we construct the principal frames and verify the hypotheses of the Harnack estimate. [Applying the resulting curvature bound to Theorem 1.2](AncientSphere/HarnackClassification.lean) yields a separate corollary.
- **Theorem 4.1 and Remark 4.3** · We construct [local principal frames](AncientSphere/BundlePrincipal.lean) and prove the [smooth spectral representation](AncientSphere/SpectralExtension.lean) needed in the maximum principle. The estimates in Remark 4.2 follow from the proof of Theorem 4.1. The alternative derivation from the curvature ball estimates of [1] is not included.
- **Theorem 4.4** · From a smooth embedded periodic curve bounding a convex region on the sphere, we obtain the [Frenet equations](AncientSphere/CurveFrenet.lean) and prove that the [polar angle](AncientSphere/CurveAzimuth.lean) makes [one turn](AncientSphere/CurveFrame.lean).

</details>

## Formalization Notes

### Proof of Theorem 1.2, p. 72

Both occurrences of $(-T_S,-T)$ should read $(-T_S,T)$, as in Lemma 6.5.

## Build and Verification

With [elan](https://github.com/leanprover/elan) installed, run the following commands at the repository root.

```sh
lake exe cache get
lake build
lake env lean Verify.lean
lake env lean --run Replay.lean
```

The [toolchain](lean-toolchain) selects Lean 4.37.0. The [manifest](lake-manifest.json) pins the dependencies.

[Verify.lean](Verify.lean) checks that the project imports all its source modules, rejects incomplete proofs and project axioms, and permits only `propext`, `Classical.choice` and `Quot.sound`. It checks the dependencies of the proofs, including stereographic projection, Blaschke’s rolling theorem and the return to the sphere in Lemma 5.2(1), and the derivative bound and mean value theorem in Lemma 6.5.

[Replay.lean](Replay.lean) rechecks the project declarations in the Lean kernel over the external imports.

<details>
<summary>Inspect the main results in Lean</summary>

```lean
import AncientSphere
open AncientSphere

#check theorem_1_2_journal
#check theorem_4_1_smooth
#check theorem_4_4_smooth

#print axioms theorem_1_2_journal
#print axioms theorem_4_1_smooth
#print axioms theorem_4_4_smooth
```

</details>

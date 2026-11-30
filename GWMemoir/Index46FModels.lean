import GWMemoir.Index46FMain
import GWMemoir.Index46Models

/-!
# Theorem 4.6 at the points whose filling is a local model of Chapter 4

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Theorem 4.6 (p. 101), with
the index `2n(1 − g) + 2c₁ + 6g − 6 + 2k` (`memoirIndex`), `2n = dim Q`.

For each family of local models of `GWMemoir.Index46Models`, the statement `Index46On o S d` on
the set `S = index46FModelSet o.a.S.A.B o.a.F (index46Lins hg)` of the smooth points at which the
filling of `F` in some centred chart is, up to topological linear isomorphisms, a linearization
of the model `g` at a smooth point.  The index there is the number of Theorem 4.6.  The
statements hold for any orientation of any sc-Fredholm section with sc⁺-sections through every
point (`OrientationRep`), in particular for the `o` of `Index_4_6`; they use the fillings of
`GWMemoir.Index46FBridge` and no hypothesis `Index46ChartModel`.

## Main results

* `index46F_const`, `index46F_split`, `index46F_glue`, `index46F_rot`, `index46F_ncGen`,
  `index46F_ncQ`, `index46F_ncLoc`, `index46F_ncNode`, `index46F_ncNeckSec`: the families of
  `GWMemoir.Index46Models`, with the same indices;
* `index46F_ncGen_witness`: for `u(y) = y₀ e₂`, the point `0` of the local strong bundle of `f_u`
  has `f_u` itself as filling and lies in the set of the family.

## What is not covered

At a smooth point of the Gromov–Witten polyfold, `CRProps` gives a filling in a centred chart
(`exists_fillerIndex_gw`), but no statement in the library identifies that filling with one of
these models; the membership in `index46FModelSet` is that identification.
-/

open Set Function Topology Filter Metric
open scoped Manifold ContDiff

namespace GWMemoir

open Polyfold Polyfold.StrongPolyfoldBundle

universe u

variable {Yb Zb : Type u} [TopologicalSpace Yb] [TopologicalSpace Zb] {pb : Yb → Zb}
  {cb : StrongPolyfoldBundle pb} {s : FredholmSection cb} (o : OrientationRep s)

/-! ## Constant maps on the three-pointed sphere -/

section Const

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q} {A : SectionAtlas (E := E) sphere3 (fun _ => q)}
  (G : GlueData A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Theorem 4.6 at fillings modelled on a constant map from `sphere3`** (`g = 0`, `k = 3`,
`c₁ = 0`, `dim Q = 2n`, `0 < δ₀`): where the filling of `F` is the Cauchy–Riemann operator
`ξ ↦ Dξ` of `H^{3,δ₀}_c(S², u*TQ)`, `u ≡ q`, its index is `memoirIndex n 0 0 3 = 2n`. -/
theorem index46F_const (hδ : 0 < δ 0) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F (index46Lins ((crSc J G δ h0 hmono).isScSmooth
      (relOpen_of_isOpen (E := secSc A δ h0 hmono) isOpen_univ).isScDomain)))
      (memoirIndex n 0 0 3) :=
  index46FOn_lins _ (index_4_6_local_const J G δ h0 hmono hδ hn).2

end Const

section Split

variable (A : SectionAtlas (E := C2) sphere3 (fun _ => (0 : C2))) (G : GlueData A) (δ : ℕ → ℝ)
  (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)

/-- **Theorem 4.6 at fillings modelled on a split bundle** `O(d) ⊕ O(d₁) ⊕ ⋯ ⊕ O(dₗ)` over
`sphere3` (`splitCR`, rank `l + 1`, `c₁ = d + d₁ + ⋯ + dₗ`, `0 < δ₀`). -/
theorem index46F_split (hδ : 0 < δ 0) (d : ℤ) (ds : List ℤ) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F
      (index46Lins ((splitCR A G δ h0 hmono d ds).T.isScSmooth
        (relOpen_of_isOpen (E := (splitCR A G δ h0 hmono d ds).X) isOpen_univ).isScDomain)))
      (memoirIndex (ds.length + 1) 0 (d + ds.sum) 3) :=
  index46FOn_lins _ (index_4_6_local_split A G δ h0 hmono hδ d ds).2

end Split

/-! ## The constant map from two spheres joined at a node -/

section Glue

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
variable (J : AlmostComplexStructure E Q) {q : Q}
  {A : SectionAtlas (E := E) twoSpheres (fun _ => q)} (hsm : NeckSmooth A) (G : GlueDataN A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **Theorem 4.6 at fillings modelled on the nodal constant map** (`twoSpheres`: `g = 0`,
`k = 4`, `c₁ = 0`, `dim Q = 2n`), in the coordinates `(a, η)` of the gluing, under the named
propositions `GlueKScSmooth` and `GlueThetaScSmooth` which make the filled section
`(a, η) ↦ T_a η` sc-smooth: the index is `dim E + 2 = memoirIndex n 0 0 4`. -/
theorem index46F_glue (hK : GlueKScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG)
    (hΘ : GlueThetaScSmooth J hsm G δ h0 hmono hA hδ hδ0 hG) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F
      (index46Lins (isScSmooth_fGlue J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ)))
      (memoirIndex n 0 0 4) := by
  refine index46FOn_lins _ fun x hx hs => ?_
  obtain ⟨hF, hI⟩ := glueFam_isScFredholm J hsm G δ h0 hmono hA hδ hδ0 hG x.1
  obtain ⟨h1, h2⟩ := isScFredholm_derivOpAt_linFam
    (T := glueFam J hsm G δ h0 hmono hA hδ hδ0 hG)
    (isScSmooth_fGlue J hsm G δ h0 hmono hA hδ hδ0 hG hK hΘ) hx hs hF
  refine ⟨h1, h2.trans ?_⟩
  rw [hI, hn, memoirIndex]
  push_cast
  ring

end Glue

/-! ## Rotations of `S²` -/

section Rot

variable {R : E3 ≃ₗᵢ[ℝ] E3} {A : SectionAtlas (E := E2) sphere3 ncMU} (hA : DiscsInCharts A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (G : GlueData A)

/-- **Theorem 4.6 at fillings modelled on a rotation `ρ` of `S²`** (`n = 1`, `c₁(ρ*TS²) = 2`,
`g = 0`, `k = 3`, `0 < δ₀`): with the sc-isomorphisms `I`, `K` of `s2Gen_rot`, on the open set
`I(ball)` where `K ∘ s2F ∘ I⁻¹` represents `f_ρ`, the index at the points whose filling has
one of its linearizations is `memoirIndex 1 0 2 3 = 6`. -/
theorem index46F_rot (hR : IsRot R) (hδ : 0 < δ 0) :
    ∃ (I : ScIso (s2SecSc hA δ h0 hmono) (rotSecSc R hA δ h0 hmono))
      (K : ScIso (s2FibSc jStd hA δ h0 hmono) (rotFibSc R hA δ h0 hmono))
      (hg : IsScSmooth ((I 0).symm ⁻¹' ball 0 (s2RegRad A))
        (scIsoConjMap I K (s2F jStd hA G δ h0 hmono))),
      (∀ w ∈ (I 0).symm ⁻¹' ball 0 (s2RegRad A), ∃ η : Section E2 sphere3,
        IsContSection (rotS R) η ∧ IsRep (A := rotAtlas R A) η w.1 ∧
        IsFormRep (A := rotAtlas R A) (s2Fu jStd (rotS R) η)
          (scIsoConjMap I K (s2F jStd hA G δ h0 hmono) w).1) ∧
      Index46On o (index46FModelSet o.a.S.A.B o.a.F (index46Lins hg)) (memoirIndex 1 0 2 3) := by
  obtain ⟨I, K, hg, -, -, -, -, -, hrep, -, -, hidx, -, -⟩ := s2Gen_rot hA δ h0 hmono G hR hδ
  refine ⟨I, K, hg, hrep, index46FOn_lins _ fun x hx hs => ⟨(hidx x hx hs).1, ?_⟩⟩
  rw [(hidx x hx hs).2]
  norm_num [memoirIndex]

end Rot

/-! ## Nonconstant maps into `ℝ⁴`, into open subsets of `E` and into `E` -/

section NcGen

variable {A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section Euc4 sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, Euc4) ∞ u)

/-- **Theorem 4.6 at fillings modelled on `f_u` at a smooth centre `u : S² → ℝ⁴`** (`J = jR4`,
`n = 2`, `c₁ = 0`, `0 < δ₀`): the index is `memoirIndex 2 0 0 3 = 4`. -/
theorem index46F_ncGen (hδ : 0 < δ 0) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F
      (index46Lins (ncGen_Fu_isScSmooth G δ h0 hmono hus))) (memoirIndex 2 0 0 3) := by
  refine index46FOn_lins _ fun x hx hs => ?_
  obtain ⟨h1, h2, -⟩ := ncGen_Fu_derivOpAt_isScFredholm G δ h0 hmono hus hδ hx hs
  refine ⟨h1, ?_⟩
  rw [h2]
  norm_num [memoirIndex]

end NcGen

/-- **The hypothesis for `f_u` itself**: for `u(y) = y₀ e₂` (`u₂` not constant), an atlas,
gluing data and `δ_n = n + 1`, the point `0` of the local strong bundle of the section
`η ↦ (η, f_u(η))` lies in `index46FModelSet` of the linearizations of `f_u`, which are
sc-Fredholm of index `memoirIndex 2 0 0 3 = 4`. -/
theorem index46F_ncGen_witness :
    ∃ (A : SectionAtlas (E := Euc4) sphere3 (fun _ => (0 : Euc4))) (G : GlueData A),
      ncGenU (show sphere3.S from pt 0) 2 ≠ ncGenU (show sphere3.S from pt 1) 2 ∧
      (∀ T ∈ index46Lins (ncGen_Fu_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono
          contMDiff_ncGenU), IsScFredholm T ∧ scIndex T = memoirIndex 2 0 0 3) ∧
      iaZero _ ∈ index46FModelSet (iaBundle _ (ncGen_fibSc contMDiff_ncGenU A ncFull_δ
          ncFull_δ_nonneg ncFull_δ_mono))
        (LocalBundle.sec (ncGen_Fu G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono contMDiff_ncGenU))
        (index46Lins (ncGen_Fu_isScSmooth G ncFull_δ ncFull_δ_nonneg ncFull_δ_mono
          contMDiff_ncGenU)) := by
  obtain ⟨A, G, hne, hidx, -⟩ := ncGen_witness
  refine ⟨A, G, hne, index46Lins_spec fun x hx hs => ⟨(hidx x hx hs).1, ?_⟩,
    index46F_mem_modelSet_ia _⟩
  rw [(hidx x hx hs).2]
  norm_num [memoirIndex]

section NcQ

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {V : TopologicalSpace.Opens E} {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {u : sphere3.S → V}

/-- **Theorem 4.6 at fillings modelled on `f_u` at a smooth centre `u : S² → V`**, `V ⊊ E`
open, from the conclusion `NcQProps` (proved by `ncQ_memoir_props` when `J_V` agrees near `u(S²)`
with an almost complex structure on `E`, so that `c₁(u*TV) = 0`): on the ball of `NcQProps`
where the map represents `f_u`, the index at the points whose filling has one of its
linearizations is `dim E = memoirIndex n 0 0 3`. -/
theorem index46F_ncQ (hV : ((V : Set E)ᶜ).Nonempty) {JV : AlmostComplexStructure E V}
    (hP : NcQProps V hV JV u A δ h0 hmono) {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    ∃ (hd : FormsDense JV (ncQ_atlas u A) δ h0 hmono) (r : ℝ) (_ : 0 < r)
      (f : (ncQ_secSc u A δ h0 hmono) 0 → (fibreSc JV (ncQ_atlas u A) δ h0 hmono hd) 0)
      (hf : IsScSmooth (Metric.ball 0 r) f),
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncQ_secSc u A δ h0 hmono) 0),
        x ∈ Metric.ball 0 r → IsRep (A := ncQ_atlas u A) η x.1 →
        IsFormRep (A := ncQ_atlas u A)
          (fun y => Ring.inverse ((ncQ_localAddition V hV).transport JV (u y) (η y)) ∘L
            sphere3.dbar JV (fun y => (ncQ_localAddition V hV).ex ⟨u y, η y⟩) y)
          ((f x).1 : (fibreBlocks A δ h0 hmono) 0)) ∧
      Index46On o (index46FModelSet o.a.S.A.B o.a.F (index46Lins hf)) (memoirIndex n 0 0 3) := by
  obtain ⟨hd, r, hr, f, hf, hrep, -, -, -, -, hidx⟩ := hP
  refine ⟨hd, r, hr, f, hf, hrep, index46FOn_lins _ fun x hx hs => ⟨(hidx x hx hs).1, ?_⟩⟩
  rw [(hidx x hx hs).2.1, hn, memoirIndex_sphere3]
  push_cast
  ring

end NcQ

section NcLoc

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) sphere3 (fun _ => (0 : E))} (G : GlueData A)
  (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  {u : Section E sphere3} (hus : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, E) ∞ u)

include G hus in
/-- **Theorem 4.6 at fillings modelled on `f_u` for an arbitrary smooth `J` on `E`** and a
smooth centre `u` (`c₁ = 0`, `0 < δ₀`): on the ball of `ncLoc_memoir_props` where the map
represents `Γ(u + η, u)⁻¹ ∂̄_J(u + η)`, the index at the points whose filling has one of its
linearizations is `dim E = memoirIndex n 0 0 3`. -/
theorem index46F_ncLoc (J : AlmostComplexStructure E E) (hδ : 0 < δ 0) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) :
    ∃ (hd : FormsDense J (ncJ_atlas u A) δ h0 hmono) (r : ℝ) (_ : 0 < r)
      (f : (ncJ_secSc u A δ h0 hmono) 0 → (fibreSc J (ncJ_atlas u A) δ h0 hmono hd) 0)
      (hf : IsScSmooth (Metric.ball 0 r) f),
      (∀ (η : Section E sphere3) (_ : IsContSection u η) (x : (ncJ_secSc u A δ h0 hmono) 0),
        x ∈ Metric.ball 0 r → IsRep (A := ncJ_atlas u A) η x.1 →
        IsFormRep (A := ncJ_atlas u A)
          (fun y => Ring.inverse ((modelLocalAddition E).transport J (u y) (η y)) ∘L
            sphere3.dbar J (u + η) y) ((f x).1 : (fibreBlocks A δ h0 hmono) 0)) ∧
      Index46On o (index46FModelSet o.a.S.A.B o.a.F (index46Lins hf)) (memoirIndex n 0 0 3) := by
  obtain ⟨hd, r, hr, f, hf, hrep, -, -, -, -, hidx⟩ := ncLoc_memoir_props G δ h0 hmono hus J hδ
  refine ⟨hd, r, hr, f, hf, hrep, index46FOn_lins _ fun x hx hs => ⟨(hidx x hx hs).1, ?_⟩⟩
  rw [(hidx x hx hs).2.1, hn, memoirIndex_sphere3]
  push_cast
  ring

end NcLoc

/-! ## Nodal nonconstant maps -/

section NcNode

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {A : SectionAtlas (E := E) twoSpheres (fun _ => (0 : E))}
  (hsm : NeckSmooth A) (G : GlueDataN A) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ)
  (hA : IsStdNeck A) (hδ : ∀ m, δ m < 2 * Real.pi) (hδ0 : 0 < δ 0) (hG : GlueCharts A)

/-- **Theorem 4.6 at fillings modelled on the filled section `f̃` near a nodal map which is
nonconstant on the cores** (`NcNodeData`, the cut-off `χ` vanishing near the polar regions of the
necks and near the nodal points; `twoSpheres`, `g = 0`, `k = 4`, `c₁ = 0`): the index is
`dim E + 2 = memoirIndex n 0 0 4`. -/
theorem index46F_ncNode (N : NcNodeData E A) (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, N.chi y' = 0)
    {n : ℕ} (hn : Module.finrank ℝ E = 2 * n) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F
      (index46Lins (N.isScSmooth_fN hsm G δ h0 hmono hA hδ hδ0 hG))) (memoirIndex n 0 0 4) := by
  refine index46FOn_lins _ fun x hx hs => ?_
  obtain ⟨h1, h2⟩ := N.memoir_proposition_4_23_1_ncNode hsm G δ h0 hmono hA hδ hδ0 hG hχ hx hs
  refine ⟨h1, ?_⟩
  rw [h2, hn, memoirIndex]
  push_cast
  ring

/-- **Theorem 4.6 at fillings modelled on the filled section `f̃` near a nodal map which is
nonconstant near the node** (`NcNeckSecData`, with the neck coefficients of `u_n`; the cut-off of
the core vanishing near the nodal points and on the polar regions, `PolarChi`): the index is
`dim E + 2 = memoirIndex n 0 0 4`. -/
theorem index46F_ncNeckSec (S : NcNeckSecData E A)
    (hχ : ∀ y ∈ ncFrPol A, ∀ᶠ y' in 𝓝 y, S.N.chi y' = 0) (hχ1 : S.PolarChi) {n : ℕ}
    (hn : Module.finrank ℝ E = 2 * n) :
    Index46On o (index46FModelSet o.a.S.A.B o.a.F
      (index46Lins (S.isScSmooth_fS hsm G δ h0 hmono hA hδ hδ0 hG))) (memoirIndex n 0 0 4) := by
  refine index46FOn_lins _ fun x hx hs => ?_
  obtain ⟨h1, h2⟩ :=
    S.memoir_proposition_4_23_1_ncNeckSec hsm G δ h0 hmono hA hδ hδ0 hG hχ hχ1 hx hs
  refine ⟨h1, ?_⟩
  rw [h2, hn, memoirIndex]
  push_cast
  ring

end NcNode

end GWMemoir

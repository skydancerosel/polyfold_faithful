import GWMemoir.General.RegularityEquation
import GWMemoir.General.FormsAlongMaps
import GWMemoir.General.GluedArea
import GWMemoir.General.HatTotalGluing
import GWMemoir.General.CRSectionLifted
import GWMemoir.General.FilledCRSectionFiller

/-!
# Regularity of maps on nodal surfaces with `∂̄_J u` of higher class

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §4.4, Theorem 4.17, Proposition 4.18 and
Lemma 4.19: if the map `u : S → Q` on a nodal Riemann surface is of class `(k, δ)`, `k ≥ 3`, and the form
`∂̄_J u = ½ (Tu + J ∘ Tu ∘ j)` is of class `(k, δ')`, `0 < δ ≤ δ' < 2π`, then `u` is of class `(k + 1, δ')`.

In a holomorphic chart `κ` of `S`, a chart `ψ` of `Q` and the coordinates `e^{-2π(s+it)}` the map
`v(s, t) = ψ(u(κ⁻¹(e^{-2π(s+it)})))` satisfies `v_s + J(v) v_t = 2 (∂̄_J u)(∂_s)` (`fderiv_polar_equation`), at the nodal
points for large `s` and, with a chart `κ` whose value at the point is not `0`, near every other point.  The two theorems on
this equation are `EndClass.regularity` and `polar_regularity`.

* **`MapClass.regularity`**: the theorem.
* **`StableMap.regularity`**: for stable maps, with the levels `(3 + n, δ_n)` and the section `∂̄_J`.
* **`MapClass.regularity_infty`**: if `∂̄_J u` is of all classes, so is `u`; in
  particular the solutions of `∂̄_J u = 0` are, `StableMap.mapClass_of_stableCR_eq_zero`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

open scoped Manifold ContDiff Topology Real
open Set Function Filter Module MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir.General

open HolAtlas GWMemoir.P1soHolChart

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  {n : ℕ} {X : NodalSurface n} {u : X.S → Q} {k : ℕ} {δ δ' : ℝ}

/-! ## 1. The equation in polar coordinates -/

/-- A map of class `(k, δ)`, `k ≥ 3`, is differentiable off the nodal points. -/
lemma MapClass.mdifferentiableAt_off (hk : 3 ≤ k) (h0 : 0 < δ) (h1 : δ ≤ 2 * π) (hu : MapClass (E := E) k δ u)
    {y : X.S} (hy : y ∉ nodalPts X) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u y :=
  ((hu.punctAdm hk h0 h1).contMDiffAt y fun h => hy (mem_nodalFinset.1 h)).mdifferentiableAt (by simp)

/-- `∂̄_J u` is complex anti-linear. -/
lemma isAntiAlong_dbarStr (J : AlmostComplexStructure E Q) (u : X.S → Q) (y : X.S) :
    IsAntiAlong (fun y => J.J (u y)) (dbarStr J X.j u) y := fun v => dbarStr_anti J X.j u y v

/-- **The equation `v_s + J(v) v_t = 2 (∂̄_J u)(∂_s)`** for `v(s, t) = ψ(u(κ⁻¹(e^{-2π(s+it)})))`. -/
theorem fderiv_polar_equation (J : AlmostComplexStructure E Q) {κ : OpenPartialHomeomorph X.S ℂ}
    (hκ : P1soHolChart X κ) {ψ : OpenPartialHomeomorph Q E} (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q)
    {p : ℝ × ℝ} (hp : expPolar p ∈ κ.target) (hy : u (κ.symm (expPolar p)) ∈ ψ.source)
    (hu : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E) u (κ.symm (expPolar p))) :
    fderiv ℝ (fun p => ψ (u (κ.symm (expPolar p)))) p (1, 0) +
        readJ J ψ (ψ (u (κ.symm (expPolar p)))) (fderiv ℝ (fun p => ψ (u (κ.symm (expPolar p)))) p (0, 1)) =
      (2 : ℝ) • polarRead u κ ψ (dbarStr J X.j u) p := by
  set y := κ.symm (expPolar p) with hyd
  have a1 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) expPolar p :=
    (areaP_hasFDerivAt_expPolar p).differentiableAt.mdifferentiableAt
  have a2 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E2) κ.symm (expPolar p) := hκ.mdiff_symm hp
  have a5 : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) ψ (u y) :=
    ((isSmoothChart_of_mem_maximalAtlas hψ).contMDiffAt hy).mdifferentiableAt (by simp)
  have a3 := dAt_comp (g := u) (f := fun q => κ.symm (expPolar q)) hu (a2.comp p a1)
  have a4 := dAt_comp (g := κ.symm) (f := expPolar) a2 a1
  have a6 := dAt_comp (g := ψ) (f := fun q => u (κ.symm (expPolar q))) a5 (hu.comp p (a2.comp p a1))
  have c2 : (dAt expPolar p : ℝ × ℝ →L[ℝ] ℂ) = expPolar p • areaPLin := by
    rw [dAt_eq_fderiv]; exact (areaP_hasFDerivAt_expPolar p).fderiv
  have key : ∀ v, fderiv ℝ (fun p => ψ (u (κ.symm (expPolar p)))) p v =
      rd ψ (u y) ((dAt u y : E2 →L[ℝ] E) (Dsymm κ (expPolar p) (expPolar p * areaPLin v))) := fun v => by
    rw [← dAt_eq_fderiv, a6, a3, a4, c2]; rfl
  have e1 : expPolar p * areaPLin (1, 0) = dPolar p := by
    rw [areaPLin_apply, dPolar]; push_cast; ring
  have e2 : expPolar p * areaPLin (0, 1) = Complex.I * dPolar p := by
    rw [areaPLin_apply, dPolar]; push_cast; ring
  rw [key, key, e1, e2, hκ.Dsymm_I hp, readJ_apply hy, rdInv_rd hψ hy]
  change _ = (2 : ℝ) • rd ψ (u y) ((1 / 2 : ℝ) • ((dAt u y : E2 →L[ℝ] E) (Dsymm κ (expPolar p) (dPolar p)) +
    J.J (u y) ((dAt u y : E2 →L[ℝ] E) (X.j.J y (Dsymm κ (expPolar p) (dPolar p))))))
  rw [map_smul, smul_smul, map_add]
  norm_num
  try rfl

/-! ## 2. The nodal points -/

lemma eventually_readJ_smooth (J : AlmostComplexStructure E Q) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) {q : Q} (hq : q ∈ ψ.source) :
    (∀ᶠ y in 𝓝 (ψ q), ContDiffAt ℝ ∞ (readJ J ψ) y) ∧
      ∀ᶠ y in 𝓝 (ψ q), ∀ v, readJ J ψ y (readJ J ψ y v) = -v := by
  have h := ψ.open_target.mem_nhds (ψ.map_source hq)
  exact ⟨by filter_upwards [h] with y hy using contDiffAt_readJ (J := J) hψ hy,
    by
      filter_upwards [h] with y hy v
      have := readJ_readJ J hψ (ψ.map_target hy) v
      rwa [ψ.right_inv hy] at this⟩

/-- **The regularity at the nodal points.** -/
theorem MapClass.regularity_node (J : AlmostComplexStructure E Q) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ')
    (h1 : δ' < 2 * π) (hu : MapClass (E := E) k δ u) {x : X.S} (hx : x ∈ nodalPts X)
    (h : FormEnd u k δ' (dbarStr J X.j u) x) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u x ∈ ψ.source) :
    NodeClass (k + 1) δ' (fun z => ψ (u z)) x := by
  obtain ⟨κ, hκ, hxκ, hκ0⟩ := p1so_exists_holChart X x
  refine ⟨κ, hκ, hxκ, hκ0, ?_⟩
  have hK := IsComplexAlong.of J hk (hu.mono le_rfl le_rfl h0.le)
  have hg := hK.formEnd_all (by omega) le_rfl hx (Eventually.of_forall fun z => isAntiAlong_dbarStr J u z) h
    hκ hxκ hκ0 hψ hy
  obtain ⟨m1, m2⟩ := eventually_readJ_smooth J hψ hy
  refine EndClass.regularity hk h0 hδ h1 m1 m2 ((hu.read hk hψ hy).node_read hx hκ hxκ hκ0)
    (hg.clm ((2 : ℝ) • ContinuousLinearMap.id ℝ E)) ?_
  obtain ⟨s, hs⟩ := eventually_polar_near (P := fun z => z ∉ nodalPts X ∧ u z ∈ ψ.source) hxκ hκ0
    ((eventually_off_node x).and ((eventually_source hu.continuous hy).filter_mono nhdsWithin_le_nhds))
  exact ⟨s, fun p hp => fderiv_polar_equation J hκ hψ (hs p hp).1 (hs p hp).2.2
    (hu.mdifferentiableAt_off hk h0 (hδ.trans h1.le) (hs p hp).2.1)⟩

/-! ## 3. The other points -/

/-- At every point there is a holomorphic chart with a value `≠ 0`. -/
lemma exists_holChart_ne_zero (X : NodalSurface n) (y : X.S) :
    ∃ κ : OpenPartialHomeomorph X.S ℂ, P1soHolChart X κ ∧ y ∈ κ.source ∧ κ y ≠ 0 := by
  obtain ⟨φ, hφ, hy, h0⟩ := p1so_exists_holChart X y
  refine ⟨φ.trans (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph, ⟨fun z hz => ?_, fun z hz => ?_,
    fun z hz v => ?_⟩, by simpa using hy, by simp [h0]⟩
  · have hz' : z ∈ φ.source := by simpa using hz
    exact ((contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun w : ℂ => w + 1).contDiffAt.contMDiffAt).comp z
      (hφ.smooth z hz')
  · have hz' : z + -1 ∈ φ.target := by
      rw [OpenPartialHomeomorph.trans_target] at hz
      exact hz.2
    have h2 : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun w : ℂ => w + -1) z :=
      (contDiff_id.add contDiff_const : ContDiff ℝ ∞ fun w : ℂ => w + -1).contDiffAt.contMDiffAt
    exact ContMDiffAt.comp (g := φ.symm) z (hφ.smooth_symm _ hz') h2
  · have hz' : z ∈ φ.source := by simpa using hz
    have e : ∀ v, X.areaMD (φ.trans (Homeomorph.addRight (1 : ℂ)).toOpenPartialHomeomorph) z v = X.areaMD φ z v := by
      intro v
      have a1 := (hφ.mdiff hz').hasMFDerivAt
      have a2 : HasFDerivAt (fun w : ℂ => w + 1) (ContinuousLinearMap.id ℝ ℂ) (φ z) := (hasFDerivAt_id _).add_const _
      have a3 := (a2.hasMFDerivAt.comp z a1).mfderiv
      have a4 := congrArg (fun T : E2 →L[ℝ] ℂ => T v) a3
      exact a4
    rw [e, e, hφ.holo z hz']

/-- **The regularity off the nodal points.** -/
theorem MapClass.regularity_off (J : AlmostComplexStructure E Q) (hk : 3 ≤ k) (h0 : 0 < δ)
    (h1 : δ ≤ 2 * π) (hu : MapClass (E := E) k δ u) {x : X.S} (hx : x ∉ nodalPts X)
    (h : ∀ y ∉ nodalPts X, FormReg u k (dbarStr J X.j u) y) {ψ : OpenPartialHomeomorph Q E}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) (hy : u x ∈ ψ.source) :
    SobInvHloc (k + 1) (fun z => ψ (u z)) x := by
  obtain ⟨κ, hκ, hxκ, hκ0⟩ := exists_holChart_ne_zero X x
  obtain ⟨p₀, hp₀, -⟩ := exists_expPolar_eq hκ0
  have ht : κ x ∈ κ.target := κ.map_source hxκ
  have hK := IsComplexAlong.of J hk (hu.mono le_rfl le_rfl h0.le)
  obtain ⟨m1, m2⟩ := eventually_readJ_smooth J hψ hy
  -- the form on the surface
  set P : X.S → E := fun z => cmat (-2 * π * κ z) (fieldRead u (fun y => J.J (u y)) ψ z)
    (formRead u κ ψ (dbarStr J X.j u) z) with hP
  have hPp : ∀ p, expPolar p ∈ κ.target → u (κ.symm (expPolar p)) ∈ ψ.source →
      polarRead u κ ψ (dbarStr J X.j u) p = P (κ.symm (expPolar p)) := fun p hp hq => by
    have h2 := IsAntiAlong.apply hκ hp (isAntiAlong_dbarStr J u (κ.symm (expPolar p))) (dPolar p) 1
    rw [mul_one] at h2
    rw [polarRead, paramRead, h2]
    simp only [hP]
    rw [formRead, κ.right_inv hp, cmat_apply, cmat_apply, map_sub, map_smul, map_smul, fieldRead_rd hψ hq, dPolar]
  have hsymm : ContinuousAt κ.symm (κ x) := κ.continuousAt_symm ht
  have hnear : ∀ᶠ z in 𝓝 x, z ∈ κ.source ∧ z ∉ nodalPts X ∧ u z ∈ ψ.source :=
    Eventually.and (κ.open_source.mem_nhds hxκ) ((eventually_off hx).and (eventually_source hu.continuous hy))
  have hnear' : ∀ᶠ ζ in 𝓝 (κ x), ζ ∈ κ.target ∧ ζ ≠ 0 ∧ κ.symm ζ ∉ nodalPts X ∧ u (κ.symm ζ) ∈ ψ.source := by
    have h2 := hsymm.eventually (by rw [κ.left_inv hxκ]; exact hnear)
    filter_upwards [h2, κ.open_target.mem_nhds ht, isOpen_ne.mem_nhds hκ0] with ζ a b c
      using ⟨b, c, a.2.1, a.2.2⟩
  have hloc : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : X.S → V} {p : ℝ × ℝ},
      expPolar p ∈ κ.target → SobInvHloc k f (κ.symm (expPolar p)) →
      SobInvAt saGL k (fun p => f (κ.symm (expPolar p))) p := fun {V _ _ f p} hp hf => by
    have h2 := (LocClass.iff_hol hκ (κ.map_target hp) f).1 hf
    rw [κ.right_inv hp] at h2
    exact gwIsoIR_sobInvAt_expPolar (g := f ∘ κ.symm) h2
  have hreg := polar_regularity (v := fun p => ψ (u (κ.symm (expPolar p))))
    (g := fun p => (2 : ℝ) • polarRead u κ ψ (dbarStr J X.j u) p) (c := ψ (u x)) (ζ₀ := κ x)
    hk m1 m2 hκ0 (fun s t => by simp only [expPolar_add_one])
    (fun s t => by simp only [polarRead, paramRead, dPolar, expPolar_add_one]) ?_ ?_ hp₀
  · have h2 := p1kt_hloc_of_polar hκ (f := fun z => ψ (u z)) (p₀ := p₀) (by rw [hp₀]; exact ht) hreg
    have e : X.polar κ p₀ = x := by
      change κ.symm (expPolar p₀) = x
      rw [hp₀, κ.left_inv hxκ]
    rwa [e] at h2
  · filter_upwards [hnear'.eventually_nhds] with ζ hζ p hp
    obtain ⟨b1, b2, b3, b4⟩ := hζ.self_of_nhds
    rw [← hp] at b1 b2 b3 b4 hζ
    refine ⟨hloc b1 ((hu.read hk hψ b4).off b3), ?_, fderiv_polar_equation J hκ hψ b1 b4
      (hu.mdifferentiableAt_off hk h0 h1 b3)⟩
    have hPl : SobInvHloc k P (κ.symm (expPolar p)) := by
      have c0 := κ.map_target b1
      have c1 : SobInvHloc k (fun z => (-2 * π * κ z : ℂ)) (κ.symm (expPolar p)) :=
        LocClass.of_smooth hk (smoothNear_dsFactor hκ c0 (by rw [κ.right_inv b1]; exact b2)).1
      have c2 := LocClass.comp hk (LocClass.pair c1 ((hK.cls _ ψ hψ b4).off b3))
        (T := fun q : ℂ × (E →L[ℝ] E) => cmat q.1 q.2) (Eventually.of_forall fun _ => contDiff_cmat.contDiffAt)
      exact sobInvHloc_clm_apply hk (by omega) le_rfl c2 (hK.formReg_all (by omega) le_rfl b3
        (Eventually.of_forall fun z => isAntiAlong_dbarStr J u z) (h _ b3) hκ c0 hψ b4)
    refine ((hloc b1 hPl).smul (h := fun _ => (2 : ℝ)) (Eventually.of_forall fun _ => contDiffAt_const)).congr ?_
    filter_upwards [continuous_expPolar.continuousAt.eventually hζ] with q hq
    rw [hPp q hq.1 hq.2.2.2]
  · intro U hU
    have h2 : ContinuousAt (fun ζ => ψ (u (κ.symm ζ))) (κ x) := by
      refine ContinuousAt.comp (g := ψ) ?_ (hu.continuous.continuousAt.comp hsymm)
      rw [κ.left_inv hxκ]; exact ψ.continuousAt hy
    filter_upwards [h2.preimage_mem_nhds (show U ∈ 𝓝 (ψ (u (κ.symm (κ x)))) by
      rw [κ.left_inv hxκ]; exact hU)] with ζ hζ p hp
    rw [hp]; exact hζ

/-! ## 4. The theorem -/

/-- **Theorem 4.17 and Proposition 4.18 (regularity)**: let `u : S → Q` be of class `(k, δ)`, `k ≥ 3`, on a nodal
Riemann surface, and `∂̄_J u` of class `(k, δ')`, `0 < δ ≤ δ' < 2π`.  Then `u` is of class `(k + 1, δ')`. -/
theorem MapClass.regularity (J : AlmostComplexStructure E Q) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ')
    (h1 : δ' < 2 * π) (hu : MapClass (E := E) k δ u) (h : FormClass u k δ' (dbarStr J X.j u)) :
    MapClass (E := E) (k + 1) δ' u := by
  refine ⟨hu.continuous, fun y => ⟨chartAt E (u y), chartAt_mem _, mem_chart_source E _, fun hy => ?_,
    fun hy => ?_⟩⟩
  · exact hu.regularity_off J hk h0 (hδ.trans h1.le) hy h.1 (chartAt_mem _) (mem_chart_source E _)
  · exact hu.regularity_node J hk h0 hδ h1 hy (h.2 y hy) (chartAt_mem _) (mem_chart_source E _)

lemma formEnd_congr {ξ ξ' : Form E X} {x : X.S} (h : FormEnd u k δ ξ x) (he : ∀ᶠ z in 𝓝[≠] x, ξ z = ξ' z) :
    FormEnd u k δ ξ' x := by
  obtain ⟨κ, h1, h2, h3, ψ, h4, h5, h6⟩ := h
  obtain ⟨s, hs⟩ := eventually_polar_near h2 h3 he
  refine ⟨κ, h1, h2, h3, ψ, h4, h5, h6.congr (s₁ := s) fun p hp => ?_⟩
  simp only [polarRead, paramRead]; rw [(hs p hp).2]

/-- The class of a form does not depend on its values at the nodal points. -/
lemma FormClass.congr_off {ξ ξ' : Form E X} (h : FormClass u k δ ξ) (he : ∀ z ∉ nodalPts X, ξ z = ξ' z) :
    FormClass u k δ ξ' := by
  refine ⟨fun y hy => ?_, fun x hx => formEnd_congr (h.2 x hx) ((eventually_off_node x).mono he)⟩
  obtain ⟨κ, h1, h2, ψ, h4, h5, h6⟩ := h.1 y hy
  refine ⟨κ, h1, h2, ψ, h4, h5, LocClass.congr h6 ?_⟩
  filter_upwards [eventually_off hy] with z hz
  simp only [formRead]; rw [he z hz]

/-- If `∂̄_J u` is of the classes `(k, δ_k)` for a sequence of weights, `0 < δ ≤ δ_k < 2π`, so is `u`. -/
theorem MapClass.regularity_infty (J : AlmostComplexStructure E Q) {d : ℕ → ℝ} (hmono : Monotone d) (h0 : 0 < d 0)
    (h1 : ∀ i, d i < 2 * π) (hu : MapClass (E := E) 3 (d 0) u)
    (h : ∀ i, FormClass u (3 + i) (d (i + 1)) (dbarStr J X.j u)) (i : ℕ) : MapClass (E := E) (3 + i) (d i) u := by
  induction i with
  | zero => exact hu
  | succ i ih => exact ih.regularity J (Nat.le_add_right 3 i) (h0.trans_le (hmono (Nat.zero_le i))) (hmono i.le_succ) (h1 _) (h i)

section Stable

variable {m : ℕ} {om : SymplecticForm E Q} {J : AlmostComplexStructure E Q}

/-- **The regularity for stable maps**: a stable map of class `(k, δ)` with `∂̄_J u` of class `(k, δ')` is of class
`(k + 1, δ')`. -/
theorem StableMap.regularity {l : ℕ} {d : ℝ} (α : StableMap om m l d) (hk : 3 ≤ k) (h0 : 0 < δ) (hδ : δ ≤ δ')
    (h1 : δ' < 2 * π) (hu : MapClass (E := E) k δ α.u) (h : FormClass α.u k δ' (stableCR J α)) :
    MapClass (E := E) (k + 1) δ' α.u :=
  hu.regularity J hk h0 hδ h1 (h.congr_off fun _ hz => stableCR_off α hz)

lemma formClass_zero (hδ : 0 ≤ δ) : FormClass u k δ (0 : Form E X) := by
  refine ⟨fun y _ => ?_, fun x _ => ?_⟩
  · obtain ⟨κ, h1, h2, -⟩ := p1so_exists_holChart X y
    refine ⟨κ, h1, h2, chartAt E (u y), chartAt_mem _, mem_chart_source E _, ?_⟩
    exact LocClass.congr (LocClass.const (0 : E)) (Eventually.of_forall fun z => (map_zero (rd _ (u z))).symm)
  · obtain ⟨κ, h1, h2, h3⟩ := p1so_exists_holChart X x
    refine ⟨κ, h1, h2, h3, chartAt E (u x), chartAt_mem _, mem_chart_source E _, ?_⟩
    have h4 : P1WiEnd k δ fun _ : ℝ × ℝ => (0 : E) - 0 := EndClass.const hδ (0 : E)
    exact h4.congr (s₁ := 0) fun p _ => by
      rw [sub_zero]; exact (map_zero (rd _ (u (κ.symm (expPolar p))))).symm

/-- **Solutions of `∂̄_J u = 0` are of every class** `(k, δ')`, `δ' < 2π`. -/
theorem StableMap.mapClass_of_stableCR_eq_zero {l : ℕ} {d : ℝ} (α : StableMap om m l d) (hl : 3 ≤ l) (hd : 0 < d)
    (hd' : d < 2 * π) (h : stableCR J α = 0) (k : ℕ) (h1 : δ' < 2 * π) (h2 : 0 ≤ δ') :
    MapClass (E := E) k δ' α.u := by
  have key : ∀ i, MapClass (E := E) (l + i) (max d δ') α.u ∨ i = 0 := fun i => by
    induction i with
    | zero => exact Or.inr rfl
    | succ i ih =>
      left
      have hm : max d δ' < 2 * π := max_lt hd' h1
      rcases ih with ih | rfl
      · exact StableMap.regularity (J := J) α (hl.trans (Nat.le_add_right l i)) (hd.trans_le (le_max_left _ _)) le_rfl hm ih
          (h ▸ formClass_zero (hd.le.trans (le_max_left _ _)))
      · exact StableMap.regularity (J := J) α hl hd (le_max_left _ _) hm (StableMap.mapClass hl hd.le α)
          (h ▸ formClass_zero (hd.le.trans (le_max_left _ _)))
  exact ((key (k + 1)).resolve_right (by omega)).mono (by omega) h2 (le_max_right _ _)

end Stable

end GWMemoir.General

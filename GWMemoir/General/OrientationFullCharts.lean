import GWMemoir.P1Ori38
import GWMemoir.General.OrientationContinuity

/-!
# Transport of orientations in charts with full fibres, for operators which need not be onto

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179 (2017), Appendix 5.11; 2021 book, §6.6 (Lemma 6.6.5, Definition 6.6.12, Theorem 6.6.13).

Near a stable map on a surface without nodes the strong bundle retraction is the identity, the tangent space
is `E₀` and the fibre is `F₀`.  The linearizations are Fredholm operators `E₀ → F₀`, in general not onto, and
the transport of orientations goes through a stabilization by smooth vectors of `F₀`.

* `fullRead`: an orientation at a chart point, read at an operator `E₀ → F₀`; **`fullRead_iff`**,
  **`eq_p1ohOr_iff_fullRead`** (the complex orientation), `isFredholm_of_full`;
* `exists_smooth_stabilization`: a Fredholm operator is onto after adding finitely many smooth vectors;
* `exists_constant_section`: a constant smooth section, cut off, is an sc⁺-section;
* `full_isStabKernels`, `full_orRay`: the stabilized kernels in a chart with full fibres;
* **`fullRead_path`**: a continuous orientation keeps its relation to an orientation over a set of operators
  along an sc-smooth path.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module
open Polyfold Polyfold.StrongRetr Polyfold.StrongBundle Polyfold.ChartPoint

noncomputable section

namespace GWMemoir.General

open GWMemoir

universe u v

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X] {PX : MPolyfold X}
  {Y : Type v} [TopologicalSpace Y] [T2Space Y] [ParacompactSpace Y] {P : Y → X}
  [∀ x, AddCommGroup (P ⁻¹' {x})] [∀ x, Module ℝ (P ⁻¹' {x})] {B : StrongBundle PX P}
  {f : X → Y}

/-! ## 1. Orientations at a chart point with full fibres, read in `E₀ → F₀` -/

section Full

/-- A subspace which is everything is the whole space. -/
def fullEquiv {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (S : Submodule ℝ V)
    (h : ∀ v, v ∈ S) : S ≃L[ℝ] V :=
  { LinearEquiv.ofTop S (eq_top_iff.2 fun v _ => h v) with
    continuous_toFun := continuous_subtype_val
    continuous_invFun := continuous_id.subtype_mk _ }

@[simp] theorem fullEquiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (S : Submodule ℝ V) (h : ∀ v, v ∈ S) (v : S) : fullEquiv S h v = v := rfl

variable {x : X} (p : ChartPoint B x) (hp : P1olFull p.c)

/-- `T_xX = E₀`. -/
abbrev fullT : ↥p.T ≃L[ℝ] p.c.φ.model.E 0 := fullEquiv p.T (p1ol_full_pT p hp)

/-- `Y_x = F₀`. -/
abbrev fullK : ↥p.K ≃L[ℝ] p.c.F 0 := fullEquiv p.K (p1ol_full_pK p hp)

/-- The orientation `o` at `T`, read at the operator `M : E₀ → F₀` which `T` restricts. -/
def fullRead {hf : B.IsScFredholmSection f} (o : p.Or f hf) {T : ↥p.T →L[ℝ] ↥p.K}
    (hT : T ∈ p.linSet f) {M : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hTM : ∀ v, (T v).1 = M v.1) :
    Module.Ray ℝ (fredholmDet M) :=
  Module.Ray.map (conjDet (fullT p hp) (fullK p hp) fun v => (hTM v).symm) (o ⟨T, hT⟩)

/-- **Comparison with an orientation over a convex set of operators `E₀ → F₀`** does not depend on the
operator. -/
theorem fullRead_iff {hf : B.IsScFredholmSection f} (o : p.Or f hf)
    {C : Set (p.c.φ.model.E 0 →L[ℝ] p.c.F 0)} {hC : ∀ T ∈ C, T.IsFredholm} (hCc : Convex ℝ C)
    (θ : LineOrientation (DetOn C hC)) {T T' : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet f)
    (hT' : T' ∈ p.linSet f) {M M' : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hTM : ∀ v, (T v).1 = M v.1)
    (hTM' : ∀ v, (T' v).1 = M' v.1) (hM : M ∈ C) (hM' : M' ∈ C) :
    fullRead p hp o hT hTM = θ ⟨M, hM⟩ ↔ fullRead p hp o hT' hTM' = θ ⟨M', hM'⟩ := by
  let A := fullT p hp
  let Γ := fullK p hp
  let C' : Set (p.c.φ.model.E 0 →L[ℝ] p.c.F 0) :=
    {N | N ∈ C ∧ ((Γ.symm : p.c.F 0 →L[ℝ] ↥p.K) ∘L N ∘L (A : ↥p.T →L[ℝ] p.c.φ.model.E 0)) ∈
      p.linSet f}
  have hmem : ∀ N ∈ C', ((Γ.symm : p.c.F 0 →L[ℝ] ↥p.K) ∘L N ∘L
      (A : ↥p.T →L[ℝ] p.c.φ.model.E 0)) ∈ p.linSet f := fun N hN => hN.2
  have hC' : ∀ N ∈ C', N.IsFredholm := fun N hN => hC N hN.1
  have hCv : Convex ℝ C' := by
    intro N₁ h₁ N₂ h₂ a b ha hb hab
    refine ⟨hCc h₁.1 h₂.1 ha hb hab, ?_⟩
    have := p.convex_linSet hf h₁.2 h₂.2 ha hb hab
    convert this using 1
    ext v
    simp
  have e : ∀ {S : ↥p.T →L[ℝ] ↥p.K} {N : p.c.φ.model.E 0 →L[ℝ] p.c.F 0}, (∀ v, (S v).1 = N v.1) →
      ((Γ.symm : p.c.F 0 →L[ℝ] ↥p.K) ∘L N ∘L (A : ↥p.T →L[ℝ] p.c.φ.model.E 0)) = S :=
    fun {S N} h => ContinuousLinearMap.ext fun v => Subtype.ext (h v).symm
  have m1 : M ∈ C' := ⟨hM, by rw [e hTM]; exact hT⟩
  have m2 : M' ∈ C' := ⟨hM', by rw [e hTM']; exact hT'⟩
  have k1 := LineOrientation.conj_apply (hC' := hC') A Γ hmem o hT m1 fun v => (hTM v).symm
  have k2 := LineOrientation.conj_apply (hC' := hC') A Γ hmem o hT' m2 fun v => (hTM' v).symm
  have key := orientation_iff_of_convex (o.conj (hC' := hC') A Γ hmem) θ hCv subset_rfl
    (fun N hN => hN.1) m1 m2
  exact (Eq.congr_left k1).symm.trans (key.trans (Eq.congr_left k2))

/-- **The complex orientation, read in `E₀ → F₀`.** -/
theorem eq_p1ohOr_iff_fullRead {hf : B.IsScFredholmSection f} (o : p.Or f hf)
    {JT : ↥p.T →L[ℝ] ↥p.T} {JK : ↥p.K →L[ℝ] ↥p.K} (hJT : ∀ v, JT (JT v) = -v)
    (hJK : ∀ k, JK (JK k) = -k) (h : ∃ D ∈ p.linSet f, ∀ v, D (JT v) = JK (D v))
    {T : ↥p.T →L[ℝ] ↥p.K} (hT : T ∈ p.linSet f) (hTJ : ∀ v, T (JT v) = JK (T v))
    {M : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hTM : ∀ v, (T v).1 = M v.1)
    {J : p.c.φ.model.E 0 →L[ℝ] p.c.φ.model.E 0} {I : p.c.F 0 →L[ℝ] p.c.F 0}
    (hJ : ∀ v, J (J v) = -v) (hI : ∀ v, I (I v) = -v) (hJv : ∀ v, (JT v).1 = J v.1)
    (hIv : ∀ v, (JK v).1 = I v.1) (hMF : M.IsFredholm) (hMJ : ∀ v, M (J v) = I (M v)) :
    o = p1ohOr p hf hJT hJK h ↔ fullRead p hp o hT hTM = p1ohDet hJ hI hMF hMJ := by
  have k := p1oh_ordDet_conj hJT hJK hJ hI (A := fullT p hp) (Γ := fullK p hp)
    (p.isFredholm_of_mem_linSet hf T hT) hMF hTJ hMJ hJv hIv fun v => (hTM v).symm
  refine (p1ohOr_eq_iff p hf hJT hJK h hT hTJ o).trans ⟨fun e => (congrArg _ e).trans k, fun e => ?_⟩
  exact (Module.Ray.map (conjDet (fullT p hp) (fullK p hp) fun v => (hTM v).symm)).injective
    (e.trans k.symm)

include hp in
/-- An operator `E₀ → F₀` whose restriction lies in `Lin(f, x)` is Fredholm. -/
theorem isFredholm_of_full (hf : B.IsScFredholmSection f) {T : ↥p.T →L[ℝ] ↥p.K}
    (hT : T ∈ p.linSet f) {M : p.c.φ.model.E 0 →L[ℝ] p.c.F 0} (hTM : ∀ v, (T v).1 = M v.1) :
    M.IsFredholm := by
  have h := isFredholm_conj_symm (fullT p hp).symm (fullK p hp).symm
    (p.isFredholm_of_mem_linSet hf T hT)
  convert h using 1
  ext v
  exact (hTM ⟨v, _⟩).symm

end Full

/-! ## 2. Smooth stabilizations -/

/-- **A Fredholm operator has a stabilization by smooth vectors.** -/
theorem exists_smooth_stabilization {E F : ScBanach} {L : E 0 →L[ℝ] F 0} (hL : L.IsFredholm) :
    ∃ (k : ℕ) (w : Fin k → F 0) (φ : (Fin k → ℝ) →L[ℝ] F 0), (∀ i, w i ∈ F.smooth) ∧
      (∀ μ, φ μ = ∑ i, μ i • w i) ∧ Surjective (L.coprod φ) := by
  obtain ⟨k, φ₀, hφ₀⟩ := exists_surjective_coprod hL
  let Φ : (Fin k → F 0) → (Fin k → ℝ) →L[ℝ] F 0 := fun w =>
    ∑ i, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k => ℝ) i).smulRight (w i)
  have hΦ : Continuous Φ := continuous_finsetSum _ fun i _ =>
    (ContinuousLinearMap.smulRightL ℝ (Fin k → ℝ) (F 0)
      (ContinuousLinearMap.proj i)).continuous.comp (continuous_apply i)
  have hΦv : ∀ w μ, Φ w μ = ∑ i, μ i • w i := fun w μ => by
    simp only [Φ, sum_apply]
    rfl
  let w₀ : Fin k → F 0 := fun i => φ₀ (Pi.single i 1)
  have h₀ : Φ w₀ = φ₀ := ContinuousLinearMap.ext fun μ => by
    rw [hΦv]
    conv_rhs => rw [← Finset.univ_sum_single μ, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  have := (isFredholm_coprod_of_surjective hL hφ₀).finite_ker
  obtain ⟨R, -, hR⟩ := p1ol_exists_P hφ₀
  have hc : Continuous fun w => L.coprod (Φ w) :=
    (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp (continuous_const.prodMk hΦ)
  have hev : ∀ᶠ w in 𝓝 w₀, ((L.coprod (Φ w)).prod R).IsInvertible :=
    hc.continuousAt.preimage_mem_nhds ((p1ol_isOpen_inv (P := R)).mem_nhds (by
      rw [h₀]; exact hR))
  have hd : Dense (Set.pi univ fun _ : Fin k => (F.smooth : Set (F 0))) :=
    dense_pi univ fun i _ => F.dense_smooth 0
  obtain ⟨U, hUs, hU, hwU⟩ := _root_.eventually_nhds_iff.1 hev
  obtain ⟨w, hws, hwU'⟩ := hd.exists_mem_open hU ⟨w₀, hwU⟩
  exact ⟨k, w, Φ w, fun i => hws i (mem_univ i), hΦv w, p1ol_surj (hUs w hwU')⟩

/-- **A constant smooth section near a point**, cut off by `β`, is an sc⁺-section. -/
theorem exists_constant_section {c : StrongBundleChart PX P} (hc : B.IsChart c) (hp : P1olFull c)
    {w : c.F 0} (hw : w ∈ c.F.smooth) {β : X → ℝ} (hβ : PX.IsScSmoothMap realPolyfold β)
    (hβs : tsupport β ⊆ c.φ.source) :
    ∃ s : X → Y, B.IsScPlusSection s ∧
      ∀ y ∈ c.φ.source, β y = 1 → c.principal s (c.φ y) = w := by
  obtain ⟨w₁, hw₁⟩ := c.F.mem_smooth_iff.1 hw 1
  have hw₁s : w₁ ∈ c.F.shift.smooth := by
    refine c.F.shift.mem_smooth_iff.2 fun m => ?_
    obtain ⟨y, hy⟩ := c.F.mem_smooth_iff.1 hw (m + 1)
    refine ⟨y, c.F.toBase_injective 1 ?_⟩
    rw [hw₁, ← hy]
    exact (c.F.shift_toBase m y).symm
  have hτ : IsScSmoothRetractMap c.φ.model.E c.φ.model.C c.φ.model.O
      (c.φ.model.E.prod c.F.shift) (c.φ.model.C ×ˢ univ) (strongShiftOne c.K)
      (fun z => (z, (fun _ => w₁ : c.φ.model.E 0 → c.F 1) z)) := by
    refine ⟨fun z hz => p1ol_full_K hp z hz _, fun R hR => ?_⟩
    have hU := R.isScDomain
    exact (R.isScSmooth.scPair hU (isScSmooth_const_of_mem_smooth hU hw₁s)).congr hU
      fun _ _ => rfl
  refine ⟨StrongBundle.cutoffSection c β fun _ => w₁,
    StrongBundle.isScPlusSection_cutoffSection_of_isChart hc hβ hβs hτ, fun y hy hβy => ?_⟩
  change (c (StrongBundle.cutoffSection c β (fun _ => w₁) (c.φ.symm (c.φ y)))).2 = w
  rw [c.φ.symm_apply_apply hy]
  refine (congrArg Prod.snd (StrongBundle.apply_cutoffSection hτ.mapsTo hy)).trans ?_
  change c.F.toBase 1 (β y • w₁) = w
  rw [hβy, one_smul, hw₁]

/-! ## 3. Transport along a path with stabilizations -/

section Path

theorem maxPow_ray_refl {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (r : Module.Ray ℝ (maxPow V)) :
    Module.Ray.map (maxPowEquiv (LinearEquiv.refl ℝ V)) r = r := by
  rw [maxPowEquiv_refl]
  exact ray_map_eq_self _ (fun _ => rfl) r

/-- The reading in the stabilized kernels is natural under conjugation. -/
theorem stabRead_conj {E F E' F' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] [NormedAddCommGroup F']
    [NormedSpace ℝ F'] [CompleteSpace F'] (A : E ≃L[ℝ] E') (Γ : F ≃L[ℝ] F') {T : E →L[ℝ] F}
    {T' : E' →L[ℝ] F'} {k : ℕ} {φ : (Fin k → ℝ) →L[ℝ] F} {φ' : (Fin k → ℝ) →L[ℝ] F'}
    (h : ∀ v, T' (A v) = Γ (T v)) (hφφ : ∀ μ, φ' μ = Γ (φ μ)) (hT : T.IsFredholm)
    (hT' : T'.IsFredholm) (hφ : Surjective (T.coprod φ)) (hφ' : Surjective (T'.coprod φ'))
    {W : Type*} [AddCommGroup W] [Module ℝ W] {L : Submodule ℝ W} [FiniteDimensional ℝ L]
    (ι : LinearMap.ker ((T.coprod φ : E × (Fin k → ℝ) →L[ℝ] F) : E × (Fin k → ℝ) →ₗ[ℝ] F) ≃ₗ[ℝ] L)
    (ι' : LinearMap.ker ((T'.coprod φ' : E' × (Fin k → ℝ) →L[ℝ] F') :
      E' × (Fin k → ℝ) →ₗ[ℝ] F') ≃ₗ[ℝ] L)
    (hι : ∀ v, ι' (conjKerEquiv (A.prodCongr (ContinuousLinearEquiv.refl ℝ (Fin k → ℝ))) Γ
      (coprod_conj A Γ h hφφ) v) = ι v) (r : Module.Ray ℝ (fredholmDet T)) :
    stabRead hT' hφ' ι' (Module.Ray.map (conjDet A Γ h) r) = stabRead hT hφ ι r := by
  rw [stabRead_apply, stabRead_apply, stabSign_conj A Γ h,
    stabRayEquiv_conjDet A Γ h hφφ hT hT' hφ hφ' ι ι' (LinearEquiv.refl ℝ L) hι r,
    maxPow_ray_refl]

variable {Q : Type*} [TopologicalSpace Q]

/-- **The kernels of the stabilized operators `M_q ⊕ φ`** in a chart with full fibres are stabilized
kernels in the sense of the propagation of orientations. -/
theorem full_isStabKernels {c : StrongBundleChart PX P} {hc : B.IsChart c} (hp : P1olFull c)
    {y : Q → X} (hy : ∀ q, y q ∈ c.φ.source) {z : Q → c.φ.model.E 1}
    (hz : ∀ q, c.φ.model.E.toBase 1 (z q) = c.φ (y q)) {S : Q → X → Y}
    (hS : ∀ q, B.IsScPlusSection (S q)) (h0 : ∀ q, IsZeroAt P (sectionAdd P f (S q)) (y q))
    {M : Q → c.φ.model.E 0 →L[ℝ] c.F 0}
    (hM : ∀ q T, P1okLin (chartPt c hc (hy q) (z q) (hz q)) (sectionAdd P f (S q)) T →
      ∀ v, (T v).1 = M q v.1) {k : ℕ} {s : Fin k → Q → X → Y} (hs : ∀ i q, IsSection P (s i q))
    {w : Fin k → c.F 0} (hsv : ∀ i q, c.principal (s i q) (c.φ (y q)) = w i)
    {φ : (Fin k → ℝ) →L[ℝ] c.F 0} (hφ : ∀ μ, φ μ = ∑ i, μ i • w i)
    (hφs : ∀ q, Surjective ((M q).coprod φ)) (Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ)))
    (hΛ : ∀ q, Λ.L q = LinearMap.ker (((M q).coprod φ : c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] c.F 0) :
      c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] c.F 0)) :
    IsStabKernels f c hc y hy S s Λ where
  isScPlusSection := hS
  zero := h0
  isSection := hs
  exists_lift q := ⟨z q, hz q⟩
  spec q x hq hxc z' hz' T hTv φ' hφ' := by
    subst hq
    obtain rfl : z' = z q := c.φ.model.E.toBase_injective 1 (hz'.trans (hz q).symm)
    have hT := hM q T hTv
    have hφφ : ∀ μ, φ μ = fullK (chartPt c hc (hy q) (z q) (hz q)) hp (φ' μ) := fun μ => by
      refine (hφ μ).trans (Eq.trans ?_ (hφ' μ).symm)
      exact Finset.sum_congr rfl fun i _ => by rw [hsv i q]
    have hh : ∀ v, M q (fullT (chartPt c hc (hy q) (z q) (hz q)) hp v) =
        fullK (chartPt c hc (hy q) (z q) (hz q)) hp (T v) := fun v => (hT v).symm
    refine ⟨fun k' => ?_, (hΛ q).trans ?_⟩
    · obtain ⟨⟨v, μ⟩, hv⟩ := hφs q k'.1
      refine ⟨((fullT (chartPt c hc (hy q) (z q) (hz q)) hp).symm v, μ), ?_⟩
      apply (fullK (chartPt c hc (hy q) (z q) (hz q)) hp).injective
      rw [ContinuousLinearMap.coprod_apply, map_add, ← hh, ← hφφ,
        ContinuousLinearEquiv.apply_symm_apply]
      exact hv
    · exact ker_coprod_conj _ _ hh hφφ

variable [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q]

set_option maxHeartbeats 1600000 in -- the chart point is unfolded several times
/-- **`orRay` in a chart with full fibres** is the reading in the kernel of `M_q ⊕ φ`. -/
theorem full_orRay (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} (hp : P1olFull c) {y : Q → X} {hy : ∀ q, y q ∈ c.φ.source} {S : Q → X → Y}
    {k : ℕ} {s : Fin k → Q → X → Y} {Λ : SubspaceFamily Q (c.φ.model.E 0 × (Fin k → ℝ))}
    (hΛ : IsStabKernels f c hc y hy S s Λ) (q : Q) {x : X} (hq : y q = x) (hx : x ∈ PX.smoothSet)
    (z : c.φ.model.E 1) (hz : c.φ.model.E.toBase 1 z = c.φ x)
    (o : (chartPt c hc (hq ▸ hy q) z hz).Or f hf) {M : c.φ.model.E 0 →L[ℝ] c.F 0}
    {T : ↥(chartPt c hc (hq ▸ hy q) z hz).T →L[ℝ] ↥(chartPt c hc (hq ▸ hy q) z hz).K}
    (hTl : P1okLin (chartPt c hc (hq ▸ hy q) z hz) (sectionAdd P f (S q)) T)
    (hTm : T ∈ (chartPt c hc (hq ▸ hy q) z hz).linSet f) (hTM : ∀ v, (T v).1 = M v.1)
    {φ : (Fin k → ℝ) →L[ℝ] c.F 0} (hφ : ∀ μ, φ μ = ∑ i, μ i • c.principal (s i q) (c.φ x))
    (hMF : M.IsFredholm) (hφs : Surjective (M.coprod φ))
    (hL : Λ.L q = LinearMap.ker ((M.coprod φ : c.φ.model.E 0 × (Fin k → ℝ) →L[ℝ] c.F 0) :
      c.φ.model.E 0 × (Fin k → ℝ) →ₗ[ℝ] c.F 0)) :
    hΛ.orRay hf q hq hx z hz o = stabRead hMF hφs (LinearEquiv.ofEq _ _ hL.symm)
      (fullRead (chartPt c hc (hq ▸ hy q) z hz) hp o hTm hTM) := by
  have h0' : IsZeroAt P (sectionAdd P f (S q)) x := hq ▸ hΛ.zero q
  obtain rfl : T = (chartPt c hc (hq ▸ hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0' :=
    ContinuousLinearMap.ext fun v => Subtype.ext (hTl v)
  have hsq := hΛ.spec q hq (hq ▸ hy q) z hz
    ((chartPt c hc (hq ▸ hy q) z hz).stabT hf (hΛ.isScPlusSection q) h0') (fun _ => rfl)
    ((chartPt c hc (hq ▸ hy q) z hz).stabPhi (fun i => s i q) (fun i => hΛ.isSection i q))
    (fun μ => ChartPoint.coe_stabPhi _ _ _ μ)
  have i1 := GWMemoir.p1ol_complT (chartPt c hc (hq ▸ hy q) z hz)
  have i2 := GWMemoir.p1ol_complK (chartPt c hc (hq ▸ hy q) z hz)
  have key := stabRead_conj (fullT (chartPt c hc (hq ▸ hy q) z hz) hp)
    (fullK (chartPt c hc (hq ▸ hy q) z hz) hp) (fun v => (hTM v).symm)
    (φ := (chartPt c hc (hq ▸ hy q) z hz).stabPhi (fun i => s i q) (fun i => hΛ.isSection i q))
    (φ' := φ) (fun μ => (hφ μ).trans (ChartPoint.coe_stabPhi (chartPt c hc (hq ▸ hy q) z hz)
      (fun i => s i q) (fun i => hΛ.isSection i q) μ).symm)
    (ChartPoint.isFredholm_of_mem_linSet _ hf _ hTm) hMF hsq.1 hφs
    (kerEquivMap (chartPt c hc (hq ▸ hy q) z hz).T.subtypeL Subtype.val_injective hsq.2)
    (LinearEquiv.ofEq _ _ hL.symm) (fun v => rfl) (o ⟨_, hTm⟩)
  exact Eq.symm key

omit [SimplyConnectedSpace Q] [LocallyPathConnectedSpace Q] [TopologicalSpace Q] in
/-- **A continuous orientation keeps its relation to an orientation over a set of operators along a
path** `ψ`, when the section `f + S_t` vanishes at `ψ_t` and has there the linearization `M_t`, which stays
in the set and is onto after the stabilization by the constant vectors `w_i`. -/
theorem fullRead_path [∀ n : ℕ, ParacompactSpace ((Fin n → ℝ) × X)]
    [∀ n : ℕ, ParacompactSpace (pullbackSpace P (Prod.snd : (Fin n → ℝ) × X → X))]
    (hf : B.IsScFredholmSection f) {c : StrongBundleChart PX P}
    {hc : B.IsChart c} (hp : P1olFull c) {U V : Set X} {hUc : U ⊆ c.φ.source} {hVU : V ⊆ U}
    {o : ∀ y (hy : y ∈ V) (hys : y ∈ PX.smoothSet), (chartPtOf c hc (hUc (hVU hy)) hys).Or f hf}
    (ho : IsContinuousOrientation f hf c hc hUc hVU o) {ψ : (Fin 1 → ℝ) → X}
    (hψ : (rnPolyfold 1).IsScSmoothMap PX ψ) (hψV : ∀ q, ψ q ∈ V)
    (hψs : ∀ q, ψ q ∈ PX.smoothSet)
    {S : (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X)}
    (hS : (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection S)
    (hS0 : ∀ q, IsZeroAt P (sectionAdd P f (Polyfold.pullbackSlice S q)) (ψ q))
    {M : (Fin 1 → ℝ) → c.φ.model.E 0 →L[ℝ] c.F 0} (hMc : Continuous M)
    (hM : ∀ q T, P1okLin (chartPtOf c hc (hUc (hVU (hψV q))) (hψs q))
      (sectionAdd P f (Polyfold.pullbackSlice S q)) T → ∀ v, (T v).1 = M q v.1)
    {k : ℕ} {s : Fin k → X → Y} (hs : ∀ i, B.IsScPlusSection (s i)) {w : Fin k → c.F 0}
    (hsv : ∀ i q, c.principal (s i) (c.φ (ψ q)) = w i) {φ : (Fin k → ℝ) →L[ℝ] c.F 0}
    (hφ : ∀ μ, φ μ = ∑ i, μ i • w i) (hφs : ∀ q, Surjective ((M q).coprod φ))
    {C : Set (c.φ.model.E 0 →L[ℝ] c.F 0)} {hC : ∀ T ∈ C, T.IsFredholm}
    (θ : LineOrientation (DetOn C hC)) (hMC : ∀ q, M q ∈ C) {T₀ T₁}
    (hT₀ : P1okLin (chartPtOf c hc (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0)))
      (sectionAdd P f (Polyfold.pullbackSlice S (pt1 0))) T₀)
    (hT₁ : P1okLin (chartPtOf c hc (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1)))
      (sectionAdd P f (Polyfold.pullbackSlice S (pt1 1))) T₁)
    (hT₀m : T₀ ∈ (chartPtOf c hc (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).linSet f)
    (hT₁m : T₁ ∈ (chartPtOf c hc (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).linSet f) :
    fullRead (chartPtOf c hc (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))) hp
        (o (ψ (pt1 0)) (hψV _) (hψs _)) hT₀m (hM _ T₀ hT₀) = θ ⟨M (pt1 0), hMC _⟩ ↔
      fullRead (chartPtOf c hc (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))) hp
        (o (ψ (pt1 1)) (hψV _) (hψs _)) hT₁m (hM _ T₁ hT₁) = θ ⟨M (pt1 1), hMC _⟩ := by
  let M' : Icc (0 : Fin 1 → ℝ) 1 → c.φ.model.E 0 →L[ℝ] c.F 0 := fun q => M q
  have hM'c : Continuous M' := hMc.comp continuous_subtype_val
  have hcp : Continuous fun q => (M' q).coprod φ :=
    (ContinuousLinearMap.coprodEquivL (S := ℝ)).continuous.comp (hM'c.prodMk continuous_const)
  obtain ⟨Λ, hL⟩ := exists_subspaceFamily_ker (fun q => (M' q).coprod φ) hcp
    (fun q => isFredholm_coprod_of_surjective (hC _ (hMC q)) (hφs q)) fun q => hφs q
  let s' : Fin k → (Fin 1 → ℝ) × X → pullbackSpace P (Prod.snd : (Fin 1 → ℝ) × X → X) := fun i =>
    paramLift (n := 1) (s i) (hs i).1
  have hs' : ∀ i, (B.pullback (MPolyfold.isScSmoothMap_snd (rnPolyfold 1) PX)).IsScPlusSection
      (s' i) := fun i => isScPlusSection_paramLift (hs i)
  have hsl : ∀ i q, Polyfold.pullbackSlice (s' i) q = s i := fun i q => rfl
  have hΛ := full_isStabKernels (f := f) (hc := hc) (Q := Icc (0 : Fin 1 → ℝ) 1) hp
    (y := fun q => ψ q) (fun q => hUc (hVU (hψV q)))
    (z := fun q => p1okZ c (hUc (hVU (hψV q))) (hψs q)) (fun q => p1okZ_spec c _ _)
    (S := fun q => Polyfold.pullbackSlice S q) (fun q => hS.pullbackSlice q) (fun q => hS0 q)
    (M := M') (fun q T hT => hM q T hT) (s := fun i q => Polyfold.pullbackSlice (s' i) q)
    (fun i q => (hs' i).1.pullbackSlice q) (w := w)
    (fun i q => (congrArg (fun g => c.principal g (c.φ (ψ q))) (hsl i q)).trans (hsv i q)) hφ
    (fun q => hφs q) Λ hL
  have hpush : IsPush f hf c hc ψ (fun q _ => hUc (hVU (hψV q))) rfl rfl
      (hUc (hVU (hψV (pt1 0)))) (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 0)) (hψs (pt1 1))
      (hΛ.push hf iccZero iccOne rfl rfl (hψs (pt1 0)) (hψs (pt1 1))
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose_spec
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose
        (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose_spec) := by
    refine ⟨S, hS, Filter.Eventually.of_forall fun q => ?_, k, s', hs', _, hΛ, rfl⟩
    have hG : IsSection (pullbackProj P Prod.snd) (sectionAdd (pullbackProj P Prod.snd)
        (paramLift (n := 1) f hf.isScSmooth.1) S) := (isSection_pullbackLift _).sectionAdd hS.1
    rw [isZeroAt_pullback_iff_pullbackSlice hG q (ψ q),
      pullbackSlice_sectionAdd_paramLift hf.isScSmooth.1 hS.1 q]
    exact hS0 q
  have hoe := ho ψ hψ (fun q _ => hVU (hψV q)) (hψV (pt1 0)) (hψV (pt1 1)) (hψs (pt1 0))
    (hψs (pt1 1)) rfl rfl _ hpush
  rw [hΛ.push_eq_orRay] at hoe
  have h2 := equiv_trans_trans_symm_apply hoe
  rw [SubspaceFamily.contEquiv_apply] at h2
  have hφ' : ∀ (q : Icc (0 : Fin 1 → ℝ) 1) μ, φ μ = ∑ i, μ i • c.principal
      (Polyfold.pullbackSlice (s' i) q) (c.φ (ψ q)) := fun q μ => (hφ μ).trans
    (Finset.sum_congr rfl fun i _ => congrArg (μ i • ·) (((congrArg (fun g => c.principal g
      (c.φ (ψ q))) (hsl i q)).trans (hsv i q)).symm))
  have r₀ := full_orRay hf hp hΛ iccZero rfl (hψs (pt1 0))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 0)))) (hψs (pt1 0))).choose_spec
    (o (ψ (pt1 0)) (hψV _) (hψs _)) hT₀ hT₀m (hM _ T₀ hT₀) (hφ' iccZero) (hC _ (hMC _)) (hφs _)
    (hL iccZero)
  have r₁ := full_orRay hf hp hΛ iccOne rfl (hψs (pt1 1))
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose
    (exists_lift_of_smooth c (hUc (hVU (hψV (pt1 1)))) (hψs (pt1 1))).choose_spec
    (o (ψ (pt1 1)) (hψV _) (hψs _)) hT₁ hT₁m (hM _ T₁ hT₁) (hφ' iccOne) (hC _ (hMC _)) (hφs _)
    (hL iccOne)
  have hθ := cont_stabRead θ M' hM'c (fun q => hMC q) (fun _ => φ) continuous_const
    (fun q => hφs q) Λ hL iccZero iccOne
  have h3 := (congrArg (Λ.cont iccZero iccOne) r₀).symm.trans (h2.trans r₁)
  constructor
  · intro e
    refine (stabRead (hC _ (hMC (pt1 1))) (hφs (pt1 1))
      (LinearEquiv.ofEq _ _ (hL iccOne).symm)).injective ?_
    exact h3.symm.trans ((congrArg (fun r => Λ.cont iccZero iccOne (stabRead (hC _ (hMC (pt1 0)))
      (hφs (pt1 0)) (LinearEquiv.ofEq _ _ (hL iccZero).symm) r)) e).trans hθ)
  · intro e
    refine (stabRead (hC _ (hMC (pt1 0))) (hφs (pt1 0))
      (LinearEquiv.ofEq _ _ (hL iccZero).symm)).injective ((Λ.contEquiv iccZero iccOne).injective ?_)
    exact h3.trans ((congrArg (stabRead (hC _ (hMC (pt1 1))) (hφs (pt1 1))
      (LinearEquiv.ofEq _ _ (hL iccOne).symm)) e).trans hθ.symm)

end Path

end GWMemoir.General

import SFT.Building.EndSpacesLocal
import SFT.Building.FormReadings

/-!
# A local criterion for sc-smooth maps into the spaces of forms

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), Lecture 11; HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, Section 3.6, the proof
of Proposition 3.39.

Let `Ξ_x`, `x` in an sc-Banach space, be `(0,1)`-forms on `S` with values in `(F, J₀)`.

* `scFormAt_ds`, `continuousAt_ds`: the values on `∂_s`, multiplied by a cut-off, near a point which is not in `W`.
* **`exists_isScSmooth_forms`**: `x ↦ Ξ_x` is an sc-smooth map into the space of the forms near `x₀`, if it is sc-smooth in holomorphic coordinates near every point which is not in `W`, and if at the
  points `z` of `W` the values on `∂_s`, for large `s`, are an sc-smooth family on the cylinder with the weights of `z`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev Polyfold.MPolyfold
open GWMemoir.Neck

noncomputable section

namespace SFT

variable {X : NodedSurface} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {J₀ : F →L[ℝ] F} (hJ : ∀ v, J₀ (J₀ v) = -v) {W : EndSystem X}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ} {Z : ScBanach} {Ξ : Z 0 → X.S → E2 →L[ℝ] F} {x₀ : Z 0} {ℓ : ℕ}

/-- The family is sc-smooth near `(x₀, y)` in a holomorphic coordinate. -/
def FormAt (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (Ξ : Z 0 → X.S → E2 →L[ℝ] F) (x₀ : Z 0) (y : X.S) : Prop :=
  ∃ φ c, X.IsHolChart φ c ∧ y ∈ φ.source ∧ ScFormAt ℓ δ h0 hmono (fun x => read X φ (Ξ x)) x₀ (φ y)

/-- The form is continuous at `y`, in a holomorphic coordinate. -/
def FormCont (η : X.S → E2 →L[ℝ] F) (y : X.S) : Prop := ∃ φ c, X.IsHolChart φ c ∧ y ∈ φ.source ∧ ContinuousAt (fun z => η z (X.vec φ z 1)) y

section Off

variable (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3) {φ φ' : OpenPartialHomeomorph X.S ℂ} {c c' y : X.S} {κ : X.S → ℝ}

/-- The coefficient of the change from `∂_x` in the coordinate `φ'` to `κ ∂_s` in the coordinate `φ`. -/
def dsCoeff (X : NodedSurface) (J₀ : F →L[ℝ] F) (φ φ' : OpenPartialHomeomorph X.S ℂ) (κ : X.S → ℝ) (y : X.S) : F →L[ℝ] F := κ y • conjMul J₀ (X.dφ φ' y (X.ds φ y))

lemma smooth_dsCoeff (hφ : X.IsHolChart φ c) (hφ' : X.IsHolChart φ' c') (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) (hy : y ∈ φ.source) (hy' : y ∈ φ'.source) :
    ContMDiffAt 𝓘(ℝ, E2) 𝓘(ℝ, F →L[ℝ] F) ∞ (dsCoeff X J₀ φ φ' κ) y := by
  have h1 := hφ'.smooth_factor hφ hy' hy (c' := fun z => -2 * Real.pi * φ z) (((ContinuousLinearMap.mul ℝ ℂ (-2 * Real.pi)).contDiff.contMDiff.contMDiffAt).comp y (hφ.smooth y hy))
  exact (hκ y).smul ((conjMul J₀).contDiff.contMDiff.contMDiffAt.comp y h1)

lemma dsCoeff_apply (hφ' : X.IsHolChart φ' c') (hy' : y ∈ φ'.source) {η : E2 →L[ℝ] F} (h : ∀ v, η (X.j.J y v) = -J₀ (η v)) :
    dsCoeff X J₀ φ φ' κ y (η (X.vec φ' y 1)) = κ y • η (X.ds φ y) := by rw [form_apply h hφ' hy' (X.ds φ y)]; rfl

include hℓ hℓ3 in
/-- **The values on `∂_s` near a point which is not in `W`.** -/
theorem scFormAt_ds (hΞ : FormAt ℓ δ h0 hmono Ξ x₀ y) (ha : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), ∀ v, Ξ q.1 q.2 (X.j.J q.2 v) = -J₀ (Ξ q.1 q.2 v)) (hφ : X.IsHolChart φ c)
    (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) (hy : (∀ᶠ z in 𝓝 y, κ z = 0) ∨ y ∈ φ.source) (hφ' : X.IsHolChart φ' c') (hy' : y ∈ φ'.source) :
    ScFormAt ℓ δ h0 hmono (fun x z => κ (φ'.symm z) • Ξ x (φ'.symm z) (X.ds φ (φ'.symm z))) x₀ (φ' y) := by
  obtain ⟨φ₀, c₀, hφ₀, hy₀, h1⟩ := hΞ
  have hz := φ'.map_source hy'
  have e := φ'.left_inv hy'
  have t : Tendsto φ'.symm (𝓝 (φ' y)) (𝓝 y) := by have := φ'.continuousAt_symm hz; rwa [ContinuousAt, e] at this
  have h2 : ScFormAt ℓ δ h0 hmono (fun x => read X φ' (Ξ x)) x₀ (φ' y) := scFormAt_change (J₀ := J₀) hℓ hℓ3 hφ₀ hφ' hz (by rwa [e]) (by rwa [e]) (by rwa [e])
  have hU := isOpen_univ (X := Z 0)
  have hθ : IsScSmooth (F := ScBanach.const ℝ) (univ : Set (Z 0)) fun _ => (0 : ℝ) := isScSmooth_const_val (isScDomain_open hU) _
  rcases hy with hy | hy
  · refine (h2.clm (0 : F →L[ℝ] F)).congr ?_
    filter_upwards [(continuousAt_snd (p := (x₀, φ' y))).eventually (t.eventually hy)] with q hq
    rw [hq, zero_smul]; rfl
  · have hs : ∀ᶠ w in 𝓝 (φ' y), w ∈ φ'.target ∧ φ'.symm w ∈ φ.source := Filter.Eventually.and (φ'.open_target.mem_nhds hz) (t.eventually (φ.open_source.mem_nhds hy))
    have h3 := scFormAt_mulP h2 hℓ hℓ3 hU (mem_univ x₀) hθ (Φ := fun w => dsCoeff X J₀ φ φ' κ (φ'.symm w.2)) (((continuousAt_snd (p := ((0 : ℝ), φ' y))).eventually hs).mono fun w hw => by
      have h4 := (smooth_dsCoeff (J₀ := J₀) hφ hφ' hκ hw.2 (φ'.map_target hw.1)).comp w.2 (hφ'.smooth_symm w.2 hw.1)
      exact ContDiffAt.comp (g := fun z => dsCoeff X J₀ φ φ' κ (φ'.symm z)) (f := Prod.snd) w (contMDiffAt_iff_contDiffAt.1 h4) contDiffAt_snd)
    refine h3.congr ?_
    have t3 : Tendsto (fun q : Z 0 × ℂ => (q.1, φ'.symm q.2)) (𝓝 (x₀, φ' y)) (𝓝 (x₀, y)) := (continuousAt_fst).prodMk_nhds (t.comp continuousAt_snd)
    filter_upwards [t3.eventually ha, (continuousAt_snd (p := (x₀, φ' y))).eventually hs] with q h5 h6
    exact dsCoeff_apply hφ' (φ'.map_target h6.1) h5

/-- The values on `∂_s` are continuous. -/
theorem continuousAt_ds {η : X.S → E2 →L[ℝ] F} (hη : FormCont η y) (ha : ∀ᶠ z in 𝓝 y, ∀ v, η z (X.j.J z v) = -J₀ (η z v)) (hφ : X.IsHolChart φ c)
    (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) (hy : (∀ᶠ z in 𝓝 y, κ z = 0) ∨ y ∈ φ.source) : ContinuousAt (fun z => κ z • η z (X.ds φ z)) y := by
  obtain ⟨φ₀, c₀, hφ₀, hy₀, h1⟩ := hη
  rcases hy with hy | hy
  · refine (continuousAt_const (y := (0 : F))).congr ?_
    filter_upwards [hy] with z hz
    rw [hz, zero_smul]
  · refine ((smooth_dsCoeff (J₀ := J₀) hφ hφ₀ hκ hy hy₀).continuousAt.clm_apply h1).congr ?_
    filter_upwards [ha, φ₀.open_source.mem_nhds hy₀] with z h2 h3
    exact dsCoeff_apply hφ₀ h3 h2

end Off

/-! ## 2. The criterion -/

section Criterion

variable (hℓ : 2 ≤ ℓ) (hℓ3 : ℓ ≤ 3)

/-- **The local conditions** on a family of forms `Ξ_x`, `x ∈ O`, at `x₀`. -/
structure IsLocalFamily (W : EndSystem X) (J₀ : F →L[ℝ] F) (ℓ : ℕ) (δ : ℕ → ℝ) (h0 : 0 ≤ δ 0) (hmono : StrictMono δ) (Ξ : Z 0 → X.S → E2 →L[ℝ] F) (x₀ : Z 0) (O : Set (Z 0)) : Prop where
  isOpen : IsOpen O
  mem : x₀ ∈ O
  anti : ∀ x ∈ O, ∀ y ∉ W.pts, ∀ v, Ξ x y (X.j.J y v) = -J₀ (Ξ x y v)
  zero : ∀ x ∈ O, ∀ y ∈ W.pts, Ξ x y = 0
  off : ∀ y ∉ W.pts, FormAt ℓ δ h0 hmono Ξ x₀ y
  cont : ∀ y ∉ W.pts, ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), FormCont (Ξ q.1) q.2
  ends : ∀ z ∈ W.pts, ∃ (φ : OpenPartialHomeomorph X.S ℂ) (s₀ : ℝ) (G : Z 0 → ℝ × ℝ → F), W.IsDisk φ z ∧ 0 ≤ s₀ ∧
    IsScCyl (fun m => W.w m z) (W.w_nonneg 0 z) (W.mono z) ℓ O G ∧
    ∀ x ∈ O, (Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → G x p = Ξ x (X.polar φ p) (X.ds φ (X.polar φ p))

variable {O : Set (Z 0)}

lemma isScSmooth_zeroMap (hO : IsScDomain Z O) (E : ScBanach) : IsScSmooth (F := E) O fun _ => 0 :=
  (⟨fun _ => 0, fun m _ => map_zero (E.incl m)⟩ : ScOperator Z E).isScSmooth hO

lemma isScSmooth_finsetSum (hO : IsScDomain Z O) {E : ScBanach} {ι : Type*} (s : Finset ι) {f : ι → Z 0 → E 0} (h : ∀ i ∈ s, IsScSmooth O (f i)) : IsScSmooth O fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using isScSmooth_zeroMap hO E
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add hO (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

include hℓ hℓ3 in
/-- **One piece**: the values `κ Ξ_x(∂_s)` in one coordinate. -/
theorem IsLocalFamily.exists_piece (h : IsLocalFamily W J₀ ℓ δ h0 hmono Ξ x₀ O) {φ : OpenPartialHomeomorph X.S ℂ} {c : X.S} (hφ : X.IsHolChart φ c) {κ : X.S → ℝ}
    (hκ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ κ) (hk : ∀ y ∉ W.pts, (∀ᶠ z in 𝓝 y, κ z = 0) ∨ y ∈ φ.source)
    (he : ∀ z ∈ W.pts, (∀ᶠ y in 𝓝 z, κ y = 0) ∨ (W.IsDisk φ z ∧ (∀ᶠ y in 𝓝 z, κ y = 1) ∧ ∃ (s₀ : ℝ) (G : Z 0 → ℝ × ℝ → F), 0 ≤ s₀ ∧
      IsScCyl (fun m => W.w m z) (W.w_nonneg 0 z) (W.mono z) ℓ O G ∧
      ∀ x ∈ O, (Continuous (G x) ∧ ∀ s t, G x (s, t + 1) = G x (s, t)) ∧ ∀ p : ℝ × ℝ, s₀ ≤ p.1 → G x p = Ξ x (X.polar φ p) (X.ds φ (X.polar φ p)))) :
    ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ u : Z 0 → (W.free.sp F ℓ hℓ) 0, IsScSmooth O₁ u ∧ ∀ x ∈ O₁, ∀ y, W.free.ev F hℓ 0 y (u x) = κ y • Ξ x y (X.ds φ y) := by
  have hd := isScDomain_open (X := Z) h.isOpen
  have ha : ∀ y ∉ W.pts, ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), ∀ v, Ξ q.1 q.2 (X.j.J q.2 v) = -J₀ (Ξ q.1 q.2 v) := fun y hy => by
    filter_upwards [prod_mem_nhds (h.isOpen.mem_nhds h.mem) (EndSystem.eventually_notMem hy)] with q hq using h.anti q.1 hq.1 q.2 hq.2
  refine EndSystem.exists_isScSmooth_of_local W.free hℓ (δ := δ) (h0 := h0) (hmono := hmono) (f := fun x y => κ y • Ξ x y (X.ds φ y)) h.isOpen h.mem ?_ ?_ ?_ ?_ ?_ ?_
  · intro c' φ' hφ' z hz hzW
    rw [EndSystem.free_pts] at hzW
    have h1 := scFormAt_ds (J₀ := J₀) hℓ hℓ3 (h.off _ hzW) (ha _ hzW) hφ hκ (hk _ hzW) hφ' (φ'.map_target hz)
    rwa [φ'.right_inv hz] at h1
  · intro y hy
    rw [EndSystem.free_pts] at hy
    have h1' : ∀ᶠ y' in 𝓝 y, (∀ᶠ z in 𝓝 y', κ z = 0) ∨ y' ∈ φ.source := by
      rcases hk y hy with h2 | h2
      · filter_upwards [h2.eventually_nhds] with z hz using Or.inl hz
      · filter_upwards [φ.open_source.mem_nhds h2] with z hz using Or.inr hz
    have h1 : ∀ᶠ q : Z 0 × X.S in 𝓝 (x₀, y), (∀ᶠ z in 𝓝 q.2, κ z = 0) ∨ q.2 ∈ φ.source := (continuousAt_snd (p := (x₀, y))).eventually h1'
    filter_upwards [h.cont y hy, h1, prod_mem_nhds (h.isOpen.mem_nhds h.mem) (EndSystem.eventually_notMem hy)] with q h2 h3 h4
    refine continuousAt_ds (J₀ := J₀) h2 ?_ hφ hκ h3
    filter_upwards [EndSystem.eventually_notMem h4.2] with z hz using h.anti q.1 h4.1 z hz
  · intro x hx y hy
    simp only [h.zero x hx y hy, _root_.zero_apply, smul_zero]
  · exact fun x _ y y' hy => absurd hy (notMem_empty _)
  · intro z hz
    rw [EndSystem.free_pts] at hz
    refine (isScSmooth_const_val hd (0 : F)).congr hd fun x hx => ?_
    simp only [h.zero x hx z hz, _root_.zero_apply, smul_zero]
  · intro z hz
    rw [EndSystem.free_pts] at hz
    rcases he z hz with h1 | ⟨hφz, h1, s₀, G, hs₀, hG, hGv⟩
    · obtain ⟨ψ, -, -, hψ, -⟩ := h.ends z hz
      obtain ⟨s, hs⟩ := hψ.hol.exists_polar_nhds h1
      refine ⟨ψ, max s 0, fun _ _ => 0, hψ.free, le_max_right _ _, fun L => ⟨fun _ => 0, isScSmooth_zeroMap hd _, fun x _ => ?_⟩, fun x hx => ⟨⟨continuous_const, fun _ _ => rfl⟩, fun p hp => ?_⟩⟩
      · filter_upwards [evC_ae (k := ℓ + 0) (hd := W.w_nonneg 0 z) hℓ 0] with p hp
        exact hp.trans ((map_zero (evL (k := ℓ + 0) (hd := W.w_nonneg 0 z) hℓ p)).trans (map_zero L).symm)
      · have h2 : κ (X.polar ψ p) = 0 := (hs p ((le_max_left _ _).trans hp)).2
        simp only [h2, zero_smul, h.zero x hx z hz, _root_.zero_apply, smul_zero, sub_zero]
    · obtain ⟨s, hs⟩ := hφz.hol.exists_polar_nhds h1
      refine ⟨φ, max s s₀, G, hφz.free, hs₀.trans (le_max_right _ _), hG, fun x hx => ⟨(hGv x hx).1, fun p hp => ?_⟩⟩
      have h2 : κ (X.polar φ p) = 1 := (hs p ((le_max_left _ _).trans hp)).2
      rw [(hGv x hx).2 p ((le_max_right _ _).trans hp)]
      simp only [h2, one_smul, h.zero x hx z hz, _root_.zero_apply, smul_zero, sub_zero]

include hℓ3 in
/-- **The criterion.** A family of forms which satisfies the local conditions is an sc-smooth map into the space of the forms near `x₀`. -/
theorem IsLocalFamily.exists_isScSmooth (h : IsLocalFamily W J₀ ℓ δ h0 hmono Ξ x₀ O) :
    ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ u : Z 0 → (W.cform hJ ℓ hℓ) 0, IsScSmooth O₁ u ∧
      ∀ x ∈ O₁, ∀ y, (EndSystem.EndBundle.const W J₀ hJ).ev hℓ 0 y (u x) = Ξ x y := by
  classical
  let _ : Fintype W.pts := W.finite_pts.fintype
  let B := EndSystem.EndBundle.const W J₀ hJ
  have hform : ∀ x ∈ O, B.IsForm (Ξ x) := fun x hx => ⟨h.anti x hx, h.zero x hx⟩
  choose φ s₀ G hφ hs₀ hG hGv using fun z : W.pts => h.ends z.1 z.2
  choose χ hχ using fun z : W.pts => (hφ z).exists_plateau
  -- the ends
  have h1 : ∀ z : W.pts, ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ u : Z 0 → (W.cform hJ ℓ hℓ) 0, IsScSmooth O₁ u ∧ ∀ x ∈ O₁, ∀ y, B.ev hℓ 0 y (u x) = χ z y ^ 2 • Ξ x y := fun z => by
    obtain ⟨O₁, a1, a2, a3, v, hv, hv'⟩ := h.exists_piece hℓ hℓ3 (hφ z).hol (hχ z).smooth (fun y hy => ((hχ z).cases (hφ z) hy z.2).imp id And.left) fun z' hz' => by
      by_cases e : z' = z
      · subst e; exact Or.inr ⟨hφ _, (hχ _).near (hφ _), s₀ _, G _, hs₀ _, hG _, hGv _⟩
      · exact Or.inl ((hχ z).zero z' (Or.inr ⟨hz', e⟩))
    obtain ⟨T, hT⟩ := (hφ z).exists_writeOp B z.2 (hχ z) hℓ
    have hd := isScDomain_open (X := Z) a1
    refine ⟨O₁, a1, a2, a3, fun x => T 0 (v x), IsScSmooth.comp hd (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hv (mapsTo_univ _ _), fun x hx y => ?_⟩
    by_cases hy : y ∈ W.pts
    · rw [h.zero x (a3 hx) y hy, smul_zero]; exact (B.ev_mem_forms _).1.zero y hy
    rw [hT 0 _ y hy, hv' x hx, map_smul, smul_smul, ← sq]
    rcases (hχ z).cases (hφ z) hy z.2 with h2 | ⟨h2, h3⟩
    · rw [h2.self_of_nhds]; simp
    · rw [EndSystem.EndBundle.antiForm_eq (hform x (a3 hx)) hy (hφ z).hol h2 h3]
  -- the rest
  let ρ : X.S → ℝ := fun y => 1 - ∑ z, χ z y ^ 2
  have hρ : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ ρ := contMDiff_const.sub (contMDiff_finsetSum fun z _ => (contDiff_id.pow 2).contMDiff.comp (hχ z).smooth)
  have hρ0 : ∀ z ∈ W.pts, ∀ᶠ y in 𝓝 z, ρ y = 0 := fun z hz => by
    have h2 : ∀ᶠ y in 𝓝 z, ∀ z' : W.pts, z' ≠ ⟨z, hz⟩ → χ z' y = 0 := eventually_all.2 fun z' => by
      by_cases e : z' = ⟨z, hz⟩
      · exact Eventually.of_forall fun _ h => absurd e h
      · filter_upwards [(hχ z').zero z (Or.inr ⟨hz, fun h => e (Subtype.ext h.symm)⟩)] with y hy _ using hy
    filter_upwards [h2, (hχ ⟨z, hz⟩).near (hφ ⟨z, hz⟩)] with y h3 h4
    simp only [ρ]
    rw [Finset.sum_eq_single ⟨z, hz⟩ (fun z' _ hz' => by rw [h3 z' hz']; ring) (fun h => absurd (Finset.mem_univ _) h), h4]; ring
  have h2 : ∀ a : W.cov.Idx, ∃ O₁ : Set (Z 0), IsOpen O₁ ∧ x₀ ∈ O₁ ∧ O₁ ⊆ O ∧ ∃ u : Z 0 → (W.cform hJ ℓ hℓ) 0, IsScSmooth O₁ u ∧ ∀ x ∈ O₁, ∀ y,
      B.ev hℓ 0 y (u x) = B.ext y (Pi.single a ((W.part a y * ρ y) • Ξ x y (X.ds (W.cov.ch a) y))) := fun a => by
    obtain ⟨O₁, a1, a2, a3, v, hv, hv'⟩ := h.exists_piece hℓ hℓ3 (W.cov.isHol a) (κ := fun y => W.part a y * ρ y) ((W.part a).contMDiff.mul hρ) (fun y hy =>
      (EndSystem.EndBundle.part_cases a hy).imp (fun h3 => h3.mono fun y h4 => by rw [h4, zero_mul]) And.left) fun z hz => Or.inl ((hρ0 z hz).mono fun y h4 => by rw [h4, mul_zero])
    obtain ⟨T, hT⟩ := B.exists_opForm (hℓ := hℓ) (E := W.free.sp F ℓ hℓ) (fun y => (B.ext y ∘L ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => F) a) ∘L W.free.ev F hℓ 0 y) fun m v => by
      simp only [ContinuousLinearMap.comp_apply, EndSystem.ev_toBase]
      exact B.ext_mem (hℓ := hℓ) (EndSystem.maps_clm (EndSystem.ev_mem v) (ContinuousLinearMap.single ℝ (fun _ : W.cov.Idx => F) a))
    refine ⟨O₁, a1, a2, a3, fun x => T 0 (v x), IsScSmooth.comp (isScDomain_open (X := Z) a1) (isScDomain_univ _) (T.isScSmooth (isScDomain_univ _)) hv (mapsTo_univ _ _), fun x hx y => ?_⟩
    refine (hT 0 _ y).trans ?_
    change B.ext y (Pi.single a (W.free.ev F hℓ 0 y (v x))) = _
    rw [hv' x hx]
  choose O₁ a1 a2 a3 u hu hu' using h1
  choose O₂ b1 b2 b3 w hw hw' using h2
  have hO : IsOpen ((⋂ z, O₁ z) ∩ (⋂ a, O₂ a) ∩ O) := ((isOpen_iInter_of_finite a1).inter (isOpen_iInter_of_finite b1)).inter h.isOpen
  have hd := isScDomain_open (X := Z) hO
  refine ⟨_, hO, ⟨⟨mem_iInter.2 a2, mem_iInter.2 b2⟩, h.mem⟩, inter_subset_right, fun x => (∑ z, u z x) + ∑ a, w a x,
    (isScSmooth_finsetSum hd _ fun z _ => IsScSmooth.of_subset hd (fun x hx => mem_iInter.1 hx.1.1 z) (hu z)).add hd
      (isScSmooth_finsetSum hd _ fun a _ => IsScSmooth.of_subset hd (fun x hx => mem_iInter.1 hx.1.2 a) (hw a)), fun x hx y => ?_⟩
  have e1 : ∑ a, B.ev hℓ 0 y (w a x) = ρ y • Ξ x y := by
    rw [Finset.sum_congr rfl fun a _ => hw' a x (mem_iInter.1 hx.1.2 a) y, ← map_sum]
    have e2 : ∑ a, (Pi.single a ((W.part a y * ρ y) • Ξ x y (X.ds (W.cov.ch a) y)) : W.cov.Idx → F) = ρ y • EndSystem.EndBundle.res W F y (Ξ x y) := by
      rw [Finset.univ_sum_single fun a => (W.part a y * ρ y) • Ξ x y (X.ds (W.cov.ch a) y)]
      funext a
      rw [Pi.smul_apply, EndSystem.EndBundle.res_apply, smul_smul, mul_comm]
    rw [e2, map_smul, EndSystem.EndBundle.ext_res (hform x hx.2)]
  rw [map_add, map_sum, map_sum, e1, Finset.sum_congr rfl fun z _ => hu' z x (mem_iInter.1 hx.1.1 z) y, ← Finset.sum_smul, ← add_smul]
  simp only [ρ, add_sub_cancel, one_smul]

end Criterion

end SFT

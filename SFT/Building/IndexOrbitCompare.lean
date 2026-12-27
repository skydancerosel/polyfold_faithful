import SFT.Building.IndexOrbitLocal

/-!
# The index after a regular point is made a puncture

Fish–Hofer, *Lectures on Polyfolds and Symplectic Field Theory* (arXiv 1808.07147), §18.3.

`W` is a system of weights, `Z` a finite set of regular points, `W⁺` the system with the additional punctures `Z`. Every section over `W` which is smooth near `Z` and zero on `Z` is a section over `W⁺`, and every
form over `W` which is smooth near `Z` is a form over `W⁺`. For a term which is adapted to a frame near `Z`, the solutions of `D h = ξ` with smooth `ξ` are smooth near `Z`, for `W` and for `W⁺`. The smooth
forms are dense in both spaces. Hence the indices differ by the dimension of the values on `Z`.

* `secZ`, `formZ`: the sections over `W` which are smooth near `Z` and vanish on `Z`; the forms which are smooth near `Z`; `mem_secs_addP`, `mem_secs_of_addP`, `mem_forms_addP`, `exists_form_of_addP`: comparison with `W⁺`.
* `dense_formZ`, `dense_formZ_addP`: the density.
* **`index_addP`**: `ind_W D = ind_{W⁺} D + 2 rk #Z`, for every term of order zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Filter Topology MeasureTheory Metric Module
open scoped Manifold ContDiff
open GWMemoir GWMemoir.General Polyfold Polyfold.CylinderSobolev
open SFT.EndSystem.EndBundle

noncomputable section

namespace SFT

variable {X : NodedSurface} {W : EndSystem X} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {F₀ : Type} [NormedAddCommGroup F₀] [NormedSpace ℂ F₀] [FiniteDimensional ℂ F₀]
  {Z : Set X.S} (hZ : Z.Finite) (hd : Disjoint Z W.pts) {B : W.EndBundle F} {A : X.S → F →L[ℝ] E2 →L[ℝ] F} {ℓ m : ℕ} {hℓ : 2 ≤ ℓ}

/-! ## 1. Sections -/

include hZ in
/-- The point `z ∈ Z` has a punctured neighbourhood of points which are regular for `W⁺`. -/
lemma eventually_addP (z : X.S) : ∀ᶠ y in 𝓝[≠] z, y ∉ (W.addP hZ hd).pts := EndSystem.eventually_ne_notMem (W := W.addP hZ hd) z

lemma notMem_pts (hd : Disjoint Z W.pts) {z : X.S} (hz : z ∈ Z) : z ∉ W.pts := fun h => disjoint_left.1 hd hz h

/-- **A section over `W` which is smooth near `Z` and zero on `Z` is a section over `W⁺`.** -/
theorem mem_secs_addP {h : X.S → F} (h1 : h ∈ B.secs ℓ hℓ m) (h2 : ∀ z ∈ Z, SmNear h z) (h3 : ∀ z ∈ Z, h z = 0) : h ∈ (B.addP hZ hd).secs ℓ hℓ m := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := EndSystem.mem_maps.1 h1.1
  refine ⟨EndSystem.mem_maps.2 ⟨a1, fun x hx => hx.elim (a2 x) (h3 x), a3, fun x hx => ?_, fun x hx => a5 x (notMem_addP hZ hd hx)⟩, fun y hy => h1.2 y (notMem_addP hZ hd hy)⟩
  rcases (mem_addP hZ hd).1 hx with hx | hx
  · exact a4 x hx
  · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
    exact ⟨φ, hφ, (h2 x hx).endClass hφ _ (W.w_pos m x).le (W.lt m x)⟩

/-- The converse. -/
theorem mem_secs_of_addP {h : X.S → F} (h1 : h ∈ (B.addP hZ hd).secs ℓ hℓ m) (h2 : ∀ z ∈ Z, SmNear h z) : h ∈ B.secs ℓ hℓ m ∧ ∀ z ∈ Z, h z = 0 := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := EndSystem.mem_maps.1 h1.1
  have h0 : ∀ z ∈ Z, h z = 0 := fun z hz => a2 z (Or.inr hz)
  refine ⟨⟨EndSystem.mem_maps.2 ⟨a1, fun x hx => a2 x (Or.inl hx), a3, fun x hx => a4 x ((mem_addP hZ hd).2 (Or.inl hx)), fun x hx => ?_⟩, fun y hy => ?_⟩, h0⟩
  · by_cases hz : x ∈ Z
    · exact hloc_of_contMDiff _ (h2 x hz)
    · exact a5 x fun h => ((mem_addP hZ hd).1 h).elim hx hz
  · by_cases hz : y ∈ Z
    · rw [h0 y hz, map_zero]
    · exact h1.2 y fun h => ((mem_addP hZ hd).1 h).elim hy hz

/-! ## 2. Forms -/

/-- A chosen coordinate at `z`. -/
def ch (z : X.S) : OpenPartialHomeomorph X.S ℂ := (X.exists_isHolChart z).choose

lemma hol_ch (z : X.S) : X.IsHolChart (ch z) z := (X.exists_isHolChart z).choose_spec

/-- The form is smooth near `z`, read in the chosen coordinate. -/
def SmIn (ξ : X.S → E2 →L[ℝ] F) (z : X.S) : Prop := ∃ r : X.S → F, SmNear r z ∧ ∀ᶠ y in 𝓝[≠] z, ξ y (X.vec (ch z) y 1) = r y

lemma SmIn.smForm {ξ : X.S → E2 →L[ℝ] F} {z : X.S} (h : SmIn ξ z) : SmForm ξ z := ⟨_, hol_ch z, h⟩

lemma SmIn.add {ξ ξ' : X.S → E2 →L[ℝ] F} {z : X.S} (h : SmIn ξ z) (h' : SmIn ξ' z) : SmIn (fun y => ξ y + ξ' y) z := by
  obtain ⟨r, h1, h2⟩ := h
  obtain ⟨r', h1', h2'⟩ := h'
  refine ⟨fun y => r y + r' y, h1.add h1', ?_⟩
  filter_upwards [h2, h2'] with y a1 a2
  rw [_root_.add_apply, a1, a2]

lemma SmIn.map {V V' : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {ξ : X.S → E2 →L[ℝ] V} {ξ' : X.S → E2 →L[ℝ] V'} {z : X.S}
    {T : X.S → V →L[ℝ] V'} (h : SmIn ξ z) (hT : SmNear T z) (e : ∀ᶠ y in 𝓝[≠] z, ξ' y = T y ∘L ξ y) : SmIn ξ' z := by
  obtain ⟨r, h1, h2⟩ := h
  refine ⟨fun y => T y (r y), hT.apply h1, ?_⟩
  filter_upwards [h2, e] with y a1 a2
  rw [a2, ← a1]; rfl

lemma smNear_const {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (c : V) (z : X.S) : SmNear (fun _ => c) z := Eventually.of_forall fun _ => contMDiffAt_const

variable (B Z ℓ) in
/-- **The forms which are smooth near `Z`.** -/
def formZ (hℓ : 2 ≤ ℓ) : Submodule ℝ ((B.sp ℓ hℓ) 0) where
  carrier := {v | ∀ z ∈ Z, SmIn (fun y => B.ev hℓ 0 y v) z}
  add_mem' h h' z hz := by simp only [map_add]; exact (h z hz).add (h' z hz)
  zero_mem' z _ := ⟨fun _ => 0, smNear_const 0 z, Eventually.of_forall fun y => by simp⟩
  smul_mem' c v h z hz := (h z hz).map (smNear_const (c • ContinuousLinearMap.id ℝ F) z) (Eventually.of_forall fun y => by rw [map_smul]; rfl)

/-- The values of an anti-linear form on coordinate vectors. -/
lemma form_vecK {ξ : X.S → E2 →L[ℝ] F} (h : B.IsForm ξ) {φ : OpenPartialHomeomorph X.S ℂ} {x y : X.S} (hφ : X.IsHolChart φ x) (hy : y ∈ φ.source) (hyW : y ∉ W.pts) (c : ℂ) :
    ξ y (X.vec φ y c) = c.re • ξ y (X.vec φ y 1) - c.im • B.K y (ξ y (X.vec φ y 1)) := by
  have h1 : X.vec φ y c = c.re • X.vec φ y 1 + c.im • X.j.J y (X.vec φ y 1) := by
    rw [hφ.J_vec hy, mul_one, ← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  rw [h1, map_add, map_smul, map_smul, h.anti y hyW, smul_neg, ← sub_eq_add_neg]

open Classical in
/-- **A form over `W` which is smooth near `Z` is a form over `W⁺`**, with the values `0` on `Z`. -/
theorem mem_forms_addP {ξ : X.S → E2 →L[ℝ] F} (h1 : ξ ∈ B.forms ℓ m) (h2 : ∀ z ∈ Z, SmIn ξ z) : (fun y => if y ∈ Z then 0 else ξ y) ∈ (B.addP hZ hd).forms ℓ m := by
  have hn : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ Z := fun x => (eventually_addP hZ hd x).mono fun y hy h => hy ((mem_addP hZ hd).2 (Or.inr h))
  refine ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩
  · have h3 : y ∉ Z := fun h => hy ((mem_addP hZ hd).2 (Or.inr h))
    simp only [if_neg h3]
    exact h1.1.anti y (notMem_addP hZ hd hy) v
  · by_cases h3 : y ∈ Z
    · simp only [if_pos h3]
    · simp only [if_neg h3]
      exact h1.1.zero y (((mem_addP hZ hd).1 hy).resolve_right h3)
  · rcases (mem_addP hZ hd).1 hx with hx | hx
    · obtain ⟨φ, hφ, h3⟩ := h1.2.1 x hx
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem (hn x)
      exact ⟨φ, hφ, h3.congr (s₁ := s) fun p hp => by beta_reduce; rw [if_neg (hs p hp).2]⟩
    · obtain ⟨r, a1, a2⟩ := h2 x hx
      have hφ := hol_ch x
      have hc : SmNear (fun y => -2 * Real.pi * ch x y) x := smooth_ds hφ hφ.1
      have hK := smNear_coeff B.K_coeff (notMem_pts hd hx)
      let g : X.S → F := fun y => (-2 * Real.pi * ch x y).re • r y + (-(-2 * Real.pi * ch x y).im) • B.K y (r y)
      have hg : SmNear g x := ((hc.clm Complex.reCLM).smul a1).add ((hc.clm (-Complex.imCLM)).smul (hK.apply a1))
      have hg0 : g x = 0 := by simp only [g, hφ.2.1]; simp
      have h4 := hg.end_sub hφ (ℓ + m) (W.w_pos m x).le (W.lt m x)
      obtain ⟨s, hs⟩ := hφ.exists_polar_mem ((a2.and (hn x)).and ((eventually_addP hZ hd x).and (nhdsWithin_le_nhds ((ch x).open_source.mem_nhds hφ.1))))
      refine ⟨ch x, hφ, h4.congr (s₁ := s) fun p hp => ?_⟩
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := (hs p hp).2
      beta_reduce
      rw [hg0, sub_zero, if_neg b2, NodedSurface.ds, form_vecK h1.1 hφ b4 (notMem_addP hZ hd b3), b1, sub_eq_add_neg, ← neg_smul]
  · obtain ⟨φ, hφ, h3⟩ := h1.2.2 y (notMem_addP hZ hd hy)
    refine ⟨φ, hφ, NodedSurface.hloc_congr h3 ?_⟩
    filter_upwards [EndSystem.eventually_notMem hy] with x hx
    rw [if_neg fun h => hx ((mem_addP hZ hd).2 (Or.inr h))]

open Classical in
/-- **Every form over `W⁺` which is smooth near `Z` comes from a form over `W`.** -/
theorem exists_form_of_addP {η : X.S → E2 →L[ℝ] F} (h1 : η ∈ (B.addP hZ hd).forms ℓ m) (h2 : ∀ z ∈ Z, SmIn η z) :
    ∃ ξ ∈ B.forms ℓ m, (∀ z ∈ Z, SmIn ξ z) ∧ (fun y => if y ∈ Z then 0 else ξ y) = η := by
  have hn : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ Z := fun x => (eventually_addP hZ hd x).mono fun y hy h => hy ((mem_addP hZ hd).2 (Or.inr h))
  choose! r a1 a2 using h2
  let e : X.S → E2 →L[ℝ] F := fun z => (Complex.reCLM ∘L X.dφ (ch z) z).smulRight (r z z) - (Complex.imCLM ∘L X.dφ (ch z) z).smulRight (B.K z (r z z))
  let ξ : X.S → E2 →L[ℝ] F := fun y => if y ∈ Z then e y else η y
  have he : ∀ y ∉ Z, ξ y = η y := fun y hy => if_neg hy
  have hz' : ∀ z ∈ Z, ξ z = e z := fun z hz => if_pos hz
  have hv : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, ξ y (X.vec (ch z) y 1) = r z y := fun z hz => by
    have h3 : ∀ᶠ y in 𝓝[≠] z, ξ y (X.vec (ch z) y 1) = r z y := by
      filter_upwards [a2 z hz, hn z] with y b1 b2
      rw [he y b2, b1]
    filter_upwards [eventually_nhdsWithin_iff.1 h3] with y hy
    by_cases h' : y = z
    · rw [h', hz' z hz]
      change (X.dφ (ch z) z (X.vec (ch z) z 1)).re • r z z - (X.dφ (ch z) z (X.vec (ch z) z 1)).im • B.K z (r z z) = r z z
      rw [(hol_ch z).dφ_vec (hol_ch z).1]; simp
    · exact hy h'
  have hP : ∀ z ∈ Z, B.P z (r z z) = r z z := fun z hz => by
    have hb : (𝓝[≠] z).NeBot := by
      by_contra hb
      obtain ⟨s, hs⟩ := (hol_ch z).exists_polar_mem (U := ∅) (by rw [not_neBot.1 hb]; exact mem_bot)
      exact ((hs (s, 0) le_rfl).2).elim
    have c1 := (a1 z hz).self_of_nhds.continuousAt
    have c2 := ((smNear_coeff B.P_coeff (notMem_pts hd hz)).self_of_nhds.continuousAt.clm_apply c1).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    refine tendsto_nhds_unique c2 ((c1.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
    filter_upwards [a2 z hz, eventually_addP hZ hd z] with y b1 b2
    rw [← b1]
    have b3 : η y (X.vec (ch z) y 1) = B.K y (η y (X.j.J y (X.vec (ch z) y 1))) := by
      have b4 := h1.1.anti y b2 (X.j.J y (X.vec (ch z) y 1))
      rw [J_J, map_neg, neg_inj] at b4
      exact b4
    rw [b3, B.P_K y (notMem_addP hZ hd b2)]
  refine ⟨ξ, ⟨⟨fun y hy v => ?_, fun y hy => ?_⟩, fun x hx => ?_, fun y hy => ?_⟩, fun z hz => ⟨r z, a1 z hz, nhdsWithin_le_nhds (hv z hz)⟩, ?_⟩
  · by_cases h3 : y ∈ Z
    · rw [hz' y h3]
      have h4 : X.dφ (ch y) y (X.j.J y v) = Complex.I * X.dφ (ch y) y v := ((hol_ch y).2.2 y (hol_ch y).1).2 v
      change (X.dφ (ch y) y (X.j.J y v)).re • r y y - (X.dφ (ch y) y (X.j.J y v)).im • B.K y (r y y) = -B.K y ((X.dφ (ch y) y v).re • r y y - (X.dφ (ch y) y v).im • B.K y (r y y))
      rw [h4, map_sub, map_smul, map_smul, B.K_K y hy, hP y h3]
      simp [sub_eq_add_neg, add_comm]
    · rw [he y h3]
      exact h1.1.anti y (fun h => ((mem_addP hZ hd).1 h).elim hy h3) v
  · rw [he y fun h => notMem_pts hd h hy]
    exact h1.1.zero y ((mem_addP hZ hd).2 (Or.inl hy))
  · obtain ⟨φ, hφ, h3⟩ := h1.2.1 x ((mem_addP hZ hd).2 (Or.inl hx))
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (hn x)
    exact ⟨φ, hφ, h3.congr (s₁ := s) fun p hp => by rw [he _ (hs p hp).2]⟩
  · by_cases h3 : y ∈ Z
    · exact ⟨ch y, hol_ch y, NodedSurface.hloc_congr (hloc_of_contMDiff _ (a1 y h3)) ((hv y h3).mono fun _ h => h.symm)⟩
    · have h4 : y ∉ (W.addP hZ hd).pts := fun h => ((mem_addP hZ hd).1 h).elim hy h3
      obtain ⟨φ, hφ, h5⟩ := h1.2.2 y h4
      refine ⟨φ, hφ, NodedSurface.hloc_congr h5 ?_⟩
      filter_upwards [EndSystem.eventually_notMem h4] with x hx
      rw [he x fun h => hx ((mem_addP hZ hd).2 (Or.inr h))]
  · funext y
    by_cases h3 : y ∈ Z
    · beta_reduce
      rw [if_pos h3, h1.1.zero y ((mem_addP hZ hd).2 (Or.inr h3))]
    · beta_reduce
      rw [if_neg h3, he y h3]

/-! ## 3. Density -/

/-- **A smooth point of the space of forms is smooth** off the points with weights. -/
theorem smNear_ev {v : (B.sp ℓ hℓ) 0} (hv : v ∈ (B.sp ℓ hℓ).smooth) {x : X.S} {φ : OpenPartialHomeomorph X.S ℂ} (hφ : X.IsHolChart φ x) {z : X.S} (hz : z ∈ φ.source) (hzW : z ∉ W.pts) :
    SmNear (fun y => B.ev hℓ 0 y v (X.vec φ y 1)) z := by
  have h1 : ∀ k : ℕ, ∀ y ∈ φ.source, y ∉ W.pts → SobInvHloc (ℓ + k) (fun y => B.ev hℓ 0 y v (X.vec φ y 1)) y := fun k y hy hyW => by
    obtain ⟨w, hw⟩ := (B.sp ℓ hℓ).mem_smoothLvl_iff.1 (show v ∈ (B.sp ℓ hℓ).smoothLvl 0 from hv) k
    have h2 := B.ev_mem_forms w
    obtain ⟨φ', a1, a2⟩ := h2.2.2 y hyW
    have h3 := h2.1.hloc_change hyW a1 hφ a1.1 hy (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero (Eventually.of_forall fun _ => contMDiffAt_const) a2 (c' := fun _ => 1)
    refine NodedSurface.hloc_congr h3 (Eventually.of_forall fun z' => ?_)
    beta_reduce
    rw [← B.ev_base w z', hw]; rfl
  have h2 : ∀ᶠ y in 𝓝 z, y ∈ φ.source ∧ y ∉ W.pts := Filter.Eventually.and (φ.open_source.mem_nhds hz) (EndSystem.eventually_notMem hzW)
  filter_upwards [h2.eventually_nhds] with y h2y
  have h3 : ∀ᶠ z in 𝓝 y, ContinuousAt (fun y => B.ev hℓ 0 y v (X.vec φ y 1)) z := by
    filter_upwards [h2y.eventually_nhds] with z' hz'
    exact (NodedSurface.mdiff_of_hloc (k := ℓ + 1) (by omega) (hz'.mono fun z'' h' => h1 1 z'' h'.1 h'.2)).continuousAt
  exact contMDiffAt_of_hloc h3 fun k => ⟨ℓ + k, by omega, (NodedSurface.isHlocNear_iff_model h3).2 (h1 k y h2y.self_of_nhds.1 h2y.self_of_nhds.2)⟩

include hd in
/-- **The forms which are smooth near `Z` are dense over `W`.** -/
theorem dense_formZ : Dense (formZ Z B ℓ hℓ : Set ((B.sp ℓ hℓ) 0)) :=
  ((B.sp ℓ hℓ).dense_smooth 0).mono fun _ hv z hz => ⟨_, smNear_ev hv (hol_ch z) (hol_ch z).1 (notMem_pts hd hz), Eventually.of_forall fun _ => rfl⟩

/-- **They are dense over `W⁺`**: near `Z` a form is approximated in the frame. -/
theorem dense_formZ_addP (𝓔 : NearFrame F₀ B Z) : Dense (formZ Z (B.addP hZ hd) ℓ hℓ : Set (((B.addP hZ hd).sp ℓ hℓ) 0)) := by
  obtain ⟨S, hS⟩ := (B.addP hZ hd).exists_mapOp (triv (W.addP hZ hd) F₀) (EndSystem.IsCoeff.of_smooth 𝓔.smooth_C) (fun y hy v => 𝓔.cplx_C y (notMem_addP hZ hd hy) v) hℓ
  obtain ⟨T, hT⟩ := (triv (W.addP hZ hd) F₀).exists_mapOp (B.addP hZ hd) (EndSystem.IsCoeff.of_smooth 𝓔.smooth_E) (fun y hy v => (𝓔.cplx_E y (notMem_addP hZ hd hy) v).symm) hℓ
  intro v
  have h1 : Continuous fun w : ((triv (W.addP hZ hd) F₀).sp ℓ hℓ) 0 => v - T 0 (S 0 v) + T 0 w := continuous_const.add (T 0).continuous
  have h2 := map_mem_closure h1 (dense_smoothForms (W := W.addP hZ hd) (F := F₀) hℓ (S 0 v)) (t := (formZ Z (B.addP hZ hd) ℓ hℓ : Set (((B.addP hZ hd).sp ℓ hℓ) 0))) fun w hw z hz => by
    obtain ⟨r, a1, a2⟩ := IsSmoothF.read_chart (show IsSmoothF (W.addP hZ hd) fun y => (triv (W.addP hZ hd) F₀).ev hℓ 0 y w from hw) (hol_ch z) (hol_ch z).1
    refine ⟨fun y => 𝓔.E y (r y), SmNear.apply (Eventually.of_forall fun y => 𝓔.smooth_E y) a1, ?_⟩
    filter_upwards [nhdsWithin_le_nhds a2, nhdsWithin_le_nhds (𝓔.proj z hz), eventually_addP hZ hd z] with y b1 b2 b3
    have b4 := ((B.addP hZ hd).ev_mem_forms v).1.anti y b3
    have b5 : ∀ u, B.P y ((B.addP hZ hd).ev hℓ 0 y v u) = (B.addP hZ hd).ev hℓ 0 y v u := fun u => by
      have b6 := b4 (X.j.J y u)
      rw [J_J, map_neg, neg_inj] at b6
      rw [b6]; exact B.P_K y (notMem_addP hZ hd b3) _
    rw [map_add, map_sub, hT, hT, hS, _root_.add_apply, _root_.sub_apply]
    simp only [ContinuousLinearMap.comp_apply]
    rw [b2, b5, sub_self, zero_add, b1 b3]
  rwa [sub_add_cancel] at h2

/-- Two forms which agree near `z`, off `z`, agree at the regular point `z`. -/
theorem forms_eq_of_punctured {ξ ξ' : X.S → E2 →L[ℝ] F} (h : ξ ∈ B.forms ℓ 0) (h' : ξ' ∈ B.forms ℓ 0) {z : X.S} (hz : z ∉ W.pts) (e : ∀ᶠ y in 𝓝[≠] z, ξ y = ξ' y) : ξ z = ξ' z := by
  obtain ⟨φ, hφ, h1⟩ := h.2.2 z hz
  obtain ⟨φ', hφ', h2⟩ := h'.2.2 z hz
  have h3 := h'.1.hloc_change hz hφ' hφ hφ'.1 hφ.1 (Eventually.of_forall fun _ => contMDiffAt_const) one_ne_zero (Eventually.of_forall fun _ => contMDiffAt_const) h2 (c' := fun _ => 1)
  have hb : (𝓝[≠] z).NeBot := by
    by_contra hb
    obtain ⟨s, hs⟩ := hφ.exists_polar_mem (U := ∅) (by rw [not_neBot.1 hb]; exact mem_bot)
    exact ((hs (s, 0) le_rfl).2).elim
  have h4 : ξ z (X.vec φ z 1) = ξ' z (X.vec φ z 1) := tendsto_nhds_unique ((SobInvHloc.continuousAt h1).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
    (((SobInvHloc.continuousAt h3).tendsto.mono_left nhdsWithin_le_nhds).congr' (e.mono fun y hy => by beta_reduce; rw [hy]))
  ext v
  rw [← hφ.vec_dφ hφ.1 v, form_vecK h.1 hφ hφ.1 hz, form_vecK h'.1 hφ hφ.1 hz, h4]

/-- Asymptotic forms depend only on the term near the points with weights. -/
theorem _root_.SFT.EndSystem.EndBundle.IsAsymptotic.congr_near {A' : X.S → F →L[ℝ] E2 →L[ℝ] F} (h : B.IsAsymptotic A) (e : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, A' y = A y) : B.IsAsymptotic A' where
  punct x hx := by
    obtain ⟨V, i1, i2, i3, ⟨Ψ⟩⟩ := h.punct x hx
    obtain ⟨s, hs⟩ := Ψ.hφ.exists_polar_nhds (e x (Or.inl hx))
    exact ⟨V, i1, i2, i3, ⟨⟨Ψ.φ, Ψ.hφ, Ψ.J₀, Ψ.S, Ψ.symm, Ψ.smooth_S, Ψ.gap, Ψ.G, Ψ.L, Ψ.a, Ψ.smooth_G, Ψ.smooth_L, Ψ.smooth_a, Ψ.per_G, Ψ.per_L, Ψ.per_a, Ψ.inv, Ψ.lim_P, Ψ.lim_K,
      fun k m => (Ψ.lim_A k m).congr (s₁ := s) fun p hp => by rw [show A' (X.polar Ψ.φ p) = A (X.polar Ψ.φ p) from (hs p hp).2], Ψ.eq_S⟩⟩⟩
  node := h.node

/-! ## 4. The operators -/

section Compare

variable (hM : B.IsMatched)

variable (Z ℓ) in
/-- **The sections which are smooth near `Z` and vanish on `Z`.** -/
def secZ (hℓ : 2 ≤ ℓ) : Submodule ℝ ((sec hM ℓ hℓ) 0) where
  carrier := {v | ∀ z ∈ Z, SmNear (fun y => sev hM hℓ 0 y v) z ∧ sev hM hℓ 0 z v = 0}
  add_mem' h h' z hz := by
    simp only [map_add]
    exact ⟨(h z hz).1.add (h' z hz).1, by rw [(h z hz).2, (h' z hz).2, add_zero]⟩
  zero_mem' z _ := by simp only [map_zero]; exact ⟨smNear_const 0 z, trivial⟩
  smul_mem' c v h z hz := by
    simp only [map_smul]
    exact ⟨(smNear_const c z).smul (h z hz).1, by rw [(h z hz).2, smul_zero]⟩

variable {hM}

/-- The operator maps sections which are smooth near `Z` to forms which are smooth near `Z`. -/
theorem smIn_cr (𝓔 : NearFrame F₀ B Z) {χ : X.S → ℝ} {z : X.S} (hz : z ∈ Z) (hzW : z ∉ W.pts) (hχ : ∀ᶠ y in 𝓝 z, χ y = 1) {h : X.S → F} (hP : ∀ᶠ y in 𝓝 z, B.P y (h y) = h y) (hs : SmNear h z) :
    SmIn (B.cr (𝓔.term χ A) h) z := by
  have hf : SmNear (fun y => 𝓔.C y (h y)) z := SmNear.apply (Eventually.of_forall fun y => 𝓔.smooth_C y) hs
  have h1 : ∀ c : ℂ, SmNear (fun y => X.d (fun x => 𝓔.C x (h x)) y (X.vec (ch z) y c)) z := fun c => by
    filter_upwards [hf.eventually_nhds, (ch z).open_source.mem_nhds (hol_ch z).1] with y a1 a2 using smooth_vec a1 (hol_ch z) a2 c
  have h2 : SmNear (fun y => (1 / 2 : ℝ) • (X.d (fun x => 𝓔.C x (h x)) y (X.vec (ch z) y 1) + frameMulI F₀ (X.d (fun x => 𝓔.C x (h x)) y (X.vec (ch z) y Complex.I)))) z :=
    (smNear_const (1 / 2 : ℝ) z).smul ((h1 1).add ((h1 Complex.I).clm (frameMulI F₀)))
  refine ⟨_, SmNear.apply (Eventually.of_forall fun y => 𝓔.smooth_E y) h2, nhdsWithin_le_nhds ?_⟩
  filter_upwards [EndSystem.eventually_notMem hzW, hχ, (𝓔.proj z hz).eventually_nhds, hP.eventually_nhds, hs, (ch z).open_source.mem_nhds (hol_ch z).1] with y a1 a2 a3 a4 a5 a6
  rw [𝓔.cr_term a1 a2 a3 a4 (a5.mdifferentiableAt (by simp)), ContinuousLinearMap.comp_apply, dbar_apply _ _ a1, (hol_ch z).J_vec a6, mul_one]; rfl

variable {D : ScOperator (sec hM (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) (B.sp ℓ hℓ)}
  {D' : ScOperator (sec (isMatched_addP hZ hd hM) (ℓ + 1) (hℓ.trans (Nat.le_succ ℓ))) ((B.addP hZ hd).sp ℓ hℓ)}

set_option maxHeartbeats 1600000 in
/-- **The comparison for the term which is adapted to the frame.** -/
theorem index_addP_term [Nonempty X.S] (𝓔 : NearFrame F₀ B Z) {χ : X.S → ℝ} (hχ : ∀ z ∈ Z, ∀ᶠ y in 𝓝 z, χ y = 1) (hE : B.IsAsymptotic (𝓔.term χ A)) (hA : B.IsZeroOrder (𝓔.term χ A))
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr (𝓔.term χ A) (fun z => sev hM (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, (B.addP hZ hd).ev hℓ m y (D' m v) = (B.addP hZ hd).cr (𝓔.term χ A) (fun z => sev (isMatched_addP hZ hd hM) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) :
    fredholmIndex (D 0) = fredholmIndex (D' 0) + 2 * finrank ℂ F₀ * Z.ncard := by
  classical
  have : Fintype Z := hZ.fintype
  have hℓ' : 2 ≤ ℓ + 1 := hℓ.trans (Nat.le_succ ℓ)
  have hzW : ∀ z ∈ Z, z ∉ W.pts := fun z hz => notMem_pts hd hz
  have hM' := isMatched_addP hZ hd hM
  have hF := ((isScFredholm_of_ends hM hA hℓ hE hD).2 0).1
  have hF' := ((isScFredholm_of_ends hM' (isZeroOrder_addP hZ hd hA) hℓ (isAsymptotic_addP hZ hd hE hA) hD').2 0).1
  let D₀ : (sec hM (ℓ + 1) hℓ') 0 →ₗ[ℝ] (B.sp ℓ hℓ) 0 := D 0
  let D₁ : (sec hM' (ℓ + 1) hℓ') 0 →ₗ[ℝ] ((B.addP hZ hd).sp ℓ hℓ) 0 := D' 0
  have f0 : HasFiniteIndex D₀ := Polyfold.IsFredholm.hasFiniteIndex hF
  have f1 : HasFiniteIndex D₁ := Polyfold.IsFredholm.hasFiniteIndex hF'
  -- the operators agree off the points with weights
  have hcr : ∀ (h : X.S → F) (y : X.S), y ∉ (W.addP hZ hd).pts → (B.addP hZ hd).cr (𝓔.term χ A) h y = B.cr (𝓔.term χ A) h y := fun h y hy => by
    rw [cr_off _ _ hy, cr_off _ _ (notMem_addP hZ hd hy)]
    congr 1
    ext v
    rw [dbar_apply _ _ hy, dbar_apply _ _ (notMem_addP hZ hd hy)]; rfl
  -- the operator between the smooth objects
  have hT : ∀ v ∈ secZ Z (ℓ + 1) hM hℓ', D₀ v ∈ formZ Z B ℓ hℓ := fun v hv z hz => by
    have h1 := smIn_cr (A := A) 𝓔 hz (hzW z hz) (hχ z hz) ((EndSystem.eventually_notMem (hzW z hz)).mono fun y hy => (sev_mem hM v).2 y hy) (hv z hz).1
    have e : (fun y => B.ev hℓ 0 y (D₀ v)) = B.cr (𝓔.term χ A) fun y => sev hM hℓ' 0 y v := funext fun y => hD 0 v y
    rw [e]; exact h1
  let T : secZ Z (ℓ + 1) hM hℓ' →ₗ[ℝ] formZ Z B ℓ hℓ := D₀.restrict hT
  -- regularity over `W`
  have hreg : ∀ v, D₀ v ∈ formZ Z B ℓ hℓ → ∀ z ∈ Z, SmNear (fun y => sev hM hℓ' 0 y v) z := fun v hv z hz => by
    have h1 := EndSystem.mem_maps.1 (sev_mem hM v).1
    refine 𝓔.regular (A := A) hz (hχ z hz) h1.1.continuousAt ?_ ?_ ?_
    · exact (EndSystem.eventually_ne_notMem (W := W) z).mono fun y hy => (sev_mem hM v).2 y hy
    · exact (EndSystem.eventually_ne_notMem (W := W) z).mono fun y hy => mdiff_sev _ hℓ _ 0 v hy
    · have e : (fun y => B.ev hℓ 0 y (D₀ v)) = B.cr (𝓔.term χ A) fun y => sev hM hℓ' 0 y v := funext fun y => hD 0 v y
      rw [← e]; exact (hv z hz).smForm
  -- first comparison
  let i₁ : secZ Z (ℓ + 1) hM hℓ' →ₗ[ℝ] (sec hM (ℓ + 1) hℓ') 0 := Submodule.subtype _
  let j₁ : formZ Z B ℓ hℓ →ₗ[ℝ] (B.sp ℓ hℓ) 0 := Submodule.subtype _
  have hj₁ : ∀ a : (LinearMap.range j₁).comap D₀, D₀ a.1 ∈ formZ Z B ℓ hℓ := fun a => by
    obtain ⟨b, hb⟩ := a.2
    rw [← hb]; exact b.2
  let R : (LinearMap.range j₁).comap D₀ →ₗ[ℝ] (Z → F₀) :=
    { toFun := fun a z => 𝓔.C z.1 (sev hM hℓ' 0 z.1 a.1)
      map_add' := fun a b => funext fun z => by simp only [Submodule.coe_add, map_add]; rfl
      map_smul' := fun c a => funext fun z => by simp only [Submodule.coe_smul, map_smul]; rfl }
  have hRs : Surjective R := fun c => by
    -- a smooth section with given values
    have hU : ∀ z : Z, (Z \ {z.1})ᶜ ∈ 𝓝 z.1 := fun z => (hZ.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    choose κ k1 k2 k3 using fun z : Z => exists_cut_one z.1 (hU z)
    let g : X.S → F₀ := fun y => ∑ z, κ z y • c z
    have hg : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F₀) ∞ g := contMDiff_finsetSum fun z _ => (k1 z).smul contMDiff_const
    have hgz : ∀ z : Z, g z.1 = c z := fun z => by
      change ∑ z', κ z' z.1 • c z' = c z
      rw [Finset.sum_eq_single z (fun z' _ hne => ?_) fun h => absurd (Finset.mem_univ _) h, (k2 z).self_of_nhds, one_smul]
      rw [image_eq_zero_of_notMem_tsupport fun h => k3 z' h ⟨z.2, fun h' => hne (Subtype.ext h'.symm)⟩, zero_smul]
    let h : X.S → F := fun y => 𝓔.E y (g y)
    have hh : ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, F) ∞ h := 𝓔.smooth_E.clm_apply hg
    have h0 : ∀ x ∈ W.pts, h x = 0 := fun x hx => by simp only [h, (𝓔.zero x hx).self_of_nhds]; rfl
    have hmem : h ∈ B.secs (ℓ + 1) hℓ' 0 := by
      refine ⟨EndSystem.mem_maps.2 ⟨hh.continuous, fun x hx => h0 x (Or.inl hx), fun x y hxy => ?_, fun x hx => ?_, fun x _ => hloc_of_contMDiff _ (Eventually.of_forall fun z => hh z)⟩, fun y hy => ?_⟩
      · rw [h0 x (Or.inr ⟨_, hxy, Sym2.mem_mk_left x y⟩), h0 y (Or.inr ⟨_, hxy, Sym2.mem_mk_right x y⟩)]
      · obtain ⟨φ, hφ⟩ := X.exists_isHolChart x
        exact ⟨φ, hφ, endClass_smooth hh hφ (by omega) (W.w_pos 0 x).le (W.lt 0 x)⟩
      · have h3 : B.K y (B.K y (h y)) = -h y := by simp only [h]; rw [𝓔.cplx_E y hy, 𝓔.cplx_E y hy, smul_smul, Complex.I_mul_I, neg_one_smul, map_neg]
        rw [B.K_K y hy] at h3
        exact neg_injective h3
    obtain ⟨v, hv⟩ := exists_sec hM hmem
    have hv' : (fun y => sev hM hℓ' 0 y v) = h := funext hv
    have hDv : D₀ v ∈ formZ Z B ℓ hℓ := fun z hz => by
      have h1 := smIn_cr (A := A) 𝓔 hz (hzW z hz) (hχ z hz) ((EndSystem.eventually_notMem (hzW z hz)).mono fun y hy => hmem.2 y hy) (Eventually.of_forall fun y => hh y)
      have e : (fun y => B.ev hℓ 0 y (D₀ v)) = B.cr (𝓔.term χ A) h := funext fun y => by rw [← hv']; exact hD 0 v y
      rw [e]; exact h1
    refine ⟨⟨v, ⟨⟨D₀ v, hDv⟩, rfl⟩⟩, funext fun z => ?_⟩
    change 𝓔.C z.1 (sev hM hℓ' 0 z.1 v) = c z
    rw [hv]
    change 𝓔.C z.1 (𝓔.E z.1 (g z.1)) = c z
    rw [(𝓔.inv z.1 z.2).self_of_nhds, hgz]
  have hRk : ∀ a, R a = 0 ↔ ∃ a', i₁ a' = a.1 := fun a => by
    constructor
    · intro ha
      refine ⟨⟨a.1, fun z hz => ⟨hreg a.1 (hj₁ a) z hz, ?_⟩⟩, rfl⟩
      have h1 : 𝓔.C z (sev hM hℓ' 0 z a.1) = 0 := congrFun ha ⟨z, hz⟩
      have h2 := (𝓔.proj z hz).self_of_nhds (sev hM hℓ' 0 z a.1)
      rw [h1, map_zero, sev_proj] at h2
      exact h2.symm
    · rintro ⟨a', ha'⟩
      refine funext fun z => ?_
      change 𝓔.C z.1 (sev hM hℓ' 0 z.1 a.1) = 0
      rw [← ha']
      change 𝓔.C z.1 (sev hM hℓ' 0 z.1 a'.1) = 0
      rw [(a'.2 z.1 z.2).2, map_zero]
  have hs₁ : ∀ b, ∃ a b', b = D₀ a + j₁ b' := fun b => by
    have := f0.finite_coker
    obtain ⟨-, ⟨v, rfl⟩, η, hη, e⟩ := sup_range_eq_top_of_dense hF.isClosed_range (dense_formZ (B := B) (hℓ := hℓ) hd) b
    exact ⟨v, ⟨η, hη⟩, e⟩
  have c₁ : ∀ s, D₀ (i₁ s) = j₁ (T s) := fun s => rfl
  have g0 : HasFiniteIndex T := (hasFiniteIndex_extend_iff (Submodule.injective_subtype _) hs₁ (Submodule.injective_subtype _) c₁ R hRs hRk).1 f0
  have e1 := linIndex_extend (Submodule.injective_subtype _) hs₁ (Submodule.injective_subtype _) c₁ R hRs hRk g0
  -- second comparison
  obtain ⟨i₂, hi₂⟩ := exists_linear_lift
    ({ toFun := fun s y => sev hM hℓ' 0 y s.1, map_add' := fun s s' => funext fun y => map_add _ s.1 s'.1, map_smul' := fun c s => funext fun y => map_smul _ c s.1 } :
      secZ Z (ℓ + 1) hM hℓ' →ₗ[ℝ] X.S → F)
    ({ toFun := fun v y => sev hM' hℓ' 0 y v, map_add' := fun v w => funext fun y => map_add _ v w, map_smul' := fun c v => funext fun y => map_smul _ c v } :
      (sec hM' (ℓ + 1) hℓ') 0 →ₗ[ℝ] X.S → F) (fun v w h => sev_inj _ fun y => congrFun h y) fun s => by
    obtain ⟨v, hv⟩ := exists_sec hM' (mem_secs_addP hZ hd (sev_mem hM s.1) (fun z hz => (s.2 z hz).1) fun z hz => (s.2 z hz).2)
    exact ⟨v, funext hv⟩
  have hi₂' : ∀ s y, sev hM' hℓ' 0 y (i₂ s) = sev hM hℓ' 0 y s.1 := fun s y => congrFun (hi₂ s) y
  obtain ⟨j₂, hj₂⟩ := exists_linear_lift
    ({ toFun := fun ξ y => if y ∈ Z then 0 else B.ev hℓ 0 y ξ.1
       map_add' := fun ξ ξ' => funext fun y => by
        change (if y ∈ Z then 0 else B.ev hℓ 0 y (ξ.1 + ξ'.1)) = (if y ∈ Z then 0 else B.ev hℓ 0 y ξ.1) + if y ∈ Z then 0 else B.ev hℓ 0 y ξ'.1
        split_ifs
        exacts [(add_zero _).symm, map_add _ _ _]
       map_smul' := fun c ξ => funext fun y => by
        change (if y ∈ Z then 0 else B.ev hℓ 0 y (c • ξ.1)) = c • if y ∈ Z then 0 else B.ev hℓ 0 y ξ.1
        split_ifs
        exacts [(smul_zero _).symm, map_smul _ _ _] } : formZ Z B ℓ hℓ →ₗ[ℝ] X.S → E2 →L[ℝ] F)
    ({ toFun := fun v y => (B.addP hZ hd).ev hℓ 0 y v, map_add' := fun v w => funext fun y => map_add _ v w, map_smul' := fun c v => funext fun y => map_smul _ c v } :
      ((B.addP hZ hd).sp ℓ hℓ) 0 →ₗ[ℝ] X.S → E2 →L[ℝ] F) (fun v w h => (B.addP hZ hd).ev_inj fun y => congrFun h y) fun ξ => by
    obtain ⟨v, hv⟩ := (B.addP hZ hd).exists_form (hℓ := hℓ) (mem_forms_addP hZ hd (B.ev_mem_forms ξ.1) ξ.2)
    exact ⟨v, funext hv⟩
  have hj₂' : ∀ ξ y, (B.addP hZ hd).ev hℓ 0 y (j₂ ξ) = if y ∈ Z then 0 else B.ev hℓ 0 y ξ.1 := fun ξ y => congrFun (hj₂ ξ) y
  have hin : Injective i₂ := fun s s' h => Subtype.ext (sev_inj _ fun y => by rw [← hi₂', ← hi₂', h])
  have hjn : Injective j₂ := fun ξ ξ' h => Subtype.ext (B.ev_inj fun y => by
    -- the values at `z ∈ Z` are the limits
    have h1 : ∀ y ∉ Z, B.ev hℓ 0 y ξ.1 = B.ev hℓ 0 y ξ'.1 := fun y hy => by
      have h2 := hj₂' ξ y
      rw [h, hj₂', if_neg hy, if_neg hy] at h2
      exact h2.symm
    by_cases hy : y ∈ Z
    · exact forms_eq_of_punctured (B.ev_mem_forms ξ.1) (B.ev_mem_forms ξ'.1) (hzW y hy) ((eventually_addP hZ hd y).mono fun x hx => h1 x fun h' => hx ((mem_addP hZ hd).2 (Or.inr h')))
    · exact h1 y hy)
  have hrange : ∀ η, η ∈ formZ Z (B.addP hZ hd) ℓ hℓ → ∃ ξ, j₂ ξ = η := fun η hη => by
    obtain ⟨ξ, a1, a2, a3⟩ := exists_form_of_addP hZ hd ((B.addP hZ hd).ev_mem_forms η) hη
    obtain ⟨v, hv⟩ := B.exists_form (hℓ := hℓ) a1
    have hv' : (fun y => B.ev hℓ 0 y v) = ξ := funext hv
    refine ⟨⟨v, fun z hz => by rw [hv']; exact a2 z hz⟩, (B.addP hZ hd).ev_inj fun y => ?_⟩
    rw [hj₂', hv]; exact congrFun a3 y
  have hjr : ∀ ξ, j₂ ξ ∈ formZ Z (B.addP hZ hd) ℓ hℓ := fun ξ z hz => by
    obtain ⟨r, a1, a2⟩ := ξ.2 z hz
    refine ⟨r, a1, ?_⟩
    filter_upwards [a2, eventually_addP hZ hd z] with y b1 b2
    rw [hj₂', if_neg fun h' => b2 ((mem_addP hZ hd).2 (Or.inr h')), b1]
  have hs₂ : ∀ b, ∃ a b', b = D₁ a + j₂ b' := fun b => by
    have := f1.finite_coker
    obtain ⟨-, ⟨v, rfl⟩, η, hη, e⟩ := sup_range_eq_top_of_dense hF'.isClosed_range (dense_formZ_addP (hℓ := hℓ) hZ hd 𝓔) b
    obtain ⟨ξ, rfl⟩ := hrange η hη
    exact ⟨v, ξ, e⟩
  have c₂ : ∀ s, D₁ (i₂ s) = j₂ (T s) := fun s => (B.addP hZ hd).ev_inj fun y => by
    have h1 : (B.addP hZ hd).ev hℓ 0 y (D₁ (i₂ s)) = (B.addP hZ hd).cr (𝓔.term χ A) (fun z => sev hM hℓ' 0 z s.1) y := by
      rw [show (fun z => sev hM hℓ' 0 z s.1) = fun z => sev hM' hℓ' 0 z (i₂ s) from funext fun z => (hi₂' s z).symm]
      exact hD' 0 (i₂ s) y
    have h2 : B.ev hℓ 0 y (T s).1 = B.cr (𝓔.term χ A) (fun z => sev hM hℓ' 0 z s.1) y := hD 0 s.1 y
    rw [h1, hj₂', h2]
    by_cases hy : y ∈ (W.addP hZ hd).pts
    · rw [cr_pt _ _ hy]
      by_cases hz : y ∈ Z
      · rw [if_pos hz]
      · rw [if_neg hz, cr_pt _ _ (((mem_addP hZ hd).1 hy).resolve_right hz)]
    · rw [if_neg fun h' => hy ((mem_addP hZ hd).2 (Or.inr h')), hcr _ _ hy]
  let R₀ : (LinearMap.range j₂).comap D₁ →ₗ[ℝ] (Fin 0 → ℝ) := 0
  have hR₀ : Surjective R₀ := fun v => ⟨0, Subsingleton.elim _ _⟩
  have hk₀ : ∀ a, R₀ a = 0 ↔ ∃ a', i₂ a' = a.1 := fun a => ⟨fun _ => by
    obtain ⟨b, hb⟩ := a.2
    have hs : D₁ a.1 ∈ formZ Z (B.addP hZ hd) ℓ hℓ := by
      have h1 := hjr b
      rwa [hb] at h1
    have h1 := sev_mem hM' a.1
    have h2 : ∀ z ∈ Z, SmNear (fun y => sev hM' hℓ' 0 y a.1) z := fun z hz => by
      refine 𝓔.regular (A := A) hz (hχ z hz) (EndSystem.mem_maps.1 h1.1).1.continuousAt ?_ ?_ ?_
      · exact (eventually_addP hZ hd z).mono fun y hy => h1.2 y hy
      · exact (eventually_addP hZ hd z).mono fun y hy => mdiff_sev _ hℓ _ 0 a.1 hy
      · refine (hs z hz).smForm.map (smNear_const (ContinuousLinearMap.id ℝ F) z) ?_
        filter_upwards [eventually_addP hZ hd z] with y hy
        rw [← hcr _ _ hy]; exact (hD' 0 a.1 y).symm
    obtain ⟨h3, h4⟩ := mem_secs_of_addP hZ hd h1 h2
    obtain ⟨v, hv⟩ := exists_sec hM h3
    have hv' : (fun y => sev hM hℓ' 0 y v) = fun y => sev hM' hℓ' 0 y a.1 := funext hv
    exact ⟨⟨v, fun z hz => ⟨by rw [hv']; exact h2 z hz, by rw [hv]; exact h4 z hz⟩⟩, sev_inj _ fun y => by rw [hi₂', hv]⟩, fun _ => rfl⟩
  have e2 := linIndex_extend hjn hs₂ hin c₂ R₀ hR₀ hk₀ g0
  have hr : finrank ℝ (Z → F₀) = 2 * finrank ℂ F₀ * Z.ncard := by
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← finrank_real_of_complex, smul_eq_mul, mul_comm]
  change linIndex D₀ = linIndex D₁ + _
  rw [e1, e2, hr]
  simp

/-- **A regular point as a puncture changes the index by the real rank**: `ind_W D = ind_{W⁺} D + 2 rk #Z`, on every level and for every term of order zero. -/
theorem index_addP [Nonempty X.S] (hV : Global.Values F₀ B) (hE : B.IsAsymptotic A) (hA : B.IsZeroOrder A)
    (hD : ∀ m v y, B.ev hℓ m y (D m v) = B.cr A (fun z => sev hM (hℓ.trans (Nat.le_succ ℓ)) m z v) y)
    (hD' : ∀ m v y, (B.addP hZ hd).ev hℓ m y (D' m v) = (B.addP hZ hd).cr A (fun z => sev (isMatched_addP hZ hd hM) (hℓ.trans (Nat.le_succ ℓ)) m z v) y) (m m' : ℕ) :
    (D m).IsFredholm ∧ fredholmIndex (D m) = fredholmIndex (D' m') + 2 * finrank ℂ F₀ * Z.ncard := by
  obtain ⟨𝓔⟩ := exists_nearFrame hV hZ hd
  obtain ⟨χ, hχ, h1, h0⟩ : ∃ χ : X.S → ℝ, ContMDiff 𝓘(ℝ, E2) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ z ∈ Z, ∀ᶠ y in 𝓝 z, χ y = 1) ∧ ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, χ y = 0 := by
    obtain ⟨V, a1, a2, a3⟩ := exists_open_between_and_isCompact_closure hZ.isCompact W.finite_pts.isClosed.isOpen_compl (subset_compl_iff_disjoint_right.2 hd)
    obtain ⟨V', b1, b2, b3⟩ := exists_open_between_and_isCompact_closure hZ.isCompact a1 a2
    obtain ⟨χ, c1, c2, -⟩ := exists_contMDiffMap_zero_one_of_isClosed 𝓘(ℝ, E2) (n := ⊤) a1.isClosed_compl (isClosed_closure (s := V')) (disjoint_left.2 fun x hx hx' => hx (b3.1 hx'))
    refine ⟨χ, χ.contMDiff, fun z hz => mem_of_superset (b1.mem_nhds (b2 hz)) fun y hy => c2 (subset_closure hy), fun x hx => ?_⟩
    exact mem_of_superset (isClosed_closure.isOpen_compl.mem_nhds fun h => a3.1 h hx) fun y hy => c1 fun h => hy (subset_closure h)
  have hA₁ := 𝓔.isZeroOrder_term hA hχ h0
  have hnear : ∀ x ∈ W.pts, ∀ᶠ y in 𝓝 x, (A - 𝓔.term χ A) y = 0 := fun x hx => (𝓔.term_near (A := A) h0 hx).mono fun y hy => by rw [Pi.sub_apply, hy, sub_self]
  have hdec : Decays W (A - 𝓔.term χ A) := fun x hx => decaysAt_of_zero (hnear x hx)
  have hdec' : Decays (W.addP hZ hd) (A - 𝓔.term χ A) := fun x hx => ((mem_addP hZ hd).1 hx).elim
    (fun h => decaysAt_of_zero (hnear x h)) fun h => decaysAt_add hZ hd (notMem_pts hd h) hA hA₁
  have hE₁ : B.IsAsymptotic (𝓔.term χ A) := hE.congr_near fun x hx => 𝓔.term_near h0 hx
  obtain ⟨D₁, hD₁⟩ := exists_crOp hM hA₁ hℓ
  obtain ⟨D₁', hD₁'⟩ := exists_crOp (isMatched_addP hZ hd hM) (isZeroOrder_addP hZ hd hA₁) hℓ
  have hE' := isAsymptotic_addP hZ hd hE hA
  have k1 := index_eq_of_decays hM hA hA₁ hdec hE hD hD₁ 0
  have k2 := index_eq_of_decays (isMatched_addP hZ hd hM) (isZeroOrder_addP hZ hd hA) (isZeroOrder_addP hZ hd hA₁) hdec' hE' hD' hD₁' 0
  have k3 := index_addP_term hZ hd 𝓔 h1 hE₁ hA₁ hD₁ hD₁'
  have k4 := (isScFredholm_of_ends hM hA hℓ hE hD).2 m
  have k5 := (isScFredholm_of_ends (isMatched_addP hZ hd hM) (isZeroOrder_addP hZ hd hA) hℓ hE' hD').2 m'
  exact ⟨k4.1, by rw [k4.2, k5.2, ← k1.2, ← k2.2, k3]⟩

end Compare

end SFT

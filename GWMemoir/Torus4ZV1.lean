import GWMemoir.Torus4ZY3

/-!
# The hat gluing of single forms on `12 | 34`, IV: the transfer of null representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §2.4 (Theorem 2.50,
pp. 49–52) and §4.3 (p. 84).

A form `φ` on `S²` represented by `0` on the sphere atlas `As` vanishes almost everywhere in every
disc chart of `As` (`zvBad_null`), and the discs `s² + (t - 1/2)² ≤ 1/16` cover `S²`.  The form
`π̂_a φ = (F₃(b) M^* φ, I_a^*(F₄(b) M^* φ))` (`zyPi`) vanishes wherever `φ ∘ M` resp. `φ ∘ M ∘ I_a`
does.  A point of a chart of the nodal atlas where `φ ∘ M ∘ ...` does not vanish is the image of a
bad point of a disc chart of `As` under a differentiable map, the chart change through
`M⁻¹`, `I_a` and the inverse of the chart (`placeInv` on the discs, the branches `zvLP` of the
logarithm on the necks).  Differentiable maps send null sets to null sets.

* `zvBad_null`: the bad points of a disc chart of `As` form a null set;
* **`zv_transfer`**: the transfer of null sets through a left inverse `κ` of `g` which is
  differentiable in the disc charts of `As`;
* `zv_disc_null`, `zv_neck_null`: the disc and the neck representatives of `π̂_a φ` vanish
  almost everywhere;
* **`t4zv_null`**: `T4zyNull` holds.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open Set Function Topology TopologicalSpace Filter MeasureTheory
open scoped Manifold ContDiff

noncomputable section

namespace GWMemoir

open Polyfold Polyfold.CylinderSobolev

section Null

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The open disc `s² + (t - 1/2)² < 1/8` of the disc charts. -/
def zvD : Set (ℝ × ℝ) := {q | q.1 ^ 2 + (q.2 - 1 / 2) ^ 2 < 1 / 8}

lemma zvD_strip {q : ℝ × ℝ} (hq : q ∈ zvD) : q ∈ (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) := by
  simp only [zvD, mem_ofPred_eq] at hq
  refine ⟨mem_univ _, ?_, ?_⟩ <;> nlinarith [sq_nonneg q.1, sq_nonneg (q.2 - 1 / 2)]

lemma zv_discCut_ne {q : ℝ × ℝ} (hq : q ∈ zvD) : discCut q ≠ 0 := by
  simp only [zvD, mem_ofPred_eq] at hq
  exact (Real.smoothTransition.pos_of_pos (by linarith)).ne'

lemma zv_mem_zvD_of_discCut {q : ℝ × ℝ} (hq : discCut q ≠ 0) : q ∈ zvD := by
  by_contra h
  simp only [zvD, mem_ofPred_eq, not_lt] at h
  exact hq (Real.smoothTransition.zero_of_nonpos (by linarith))

/-- A linear map on `E2` vanishing on the two coordinate vectors, with all coordinates. -/
lemma zv_clm_eq_zero (L : E2 →L[ℝ] E)
    (h : ∀ (d : Fin 2) (k : Fin (Module.finrank ℝ E)), crd k (L (EuclideanSpace.single d 1)) = 0) :
    L = 0 := by
  have hb : ∀ d : Fin 2, L (EuclideanSpace.single d 1) = 0 := fun d =>
    (Module.finBasis ℝ E).forall_coord_eq_zero_iff.1 (h d)
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = (v 0) • EuclideanSpace.single 0 1 + (v 1) • EuclideanSpace.single 1 1 := by
    ext i; fin_cases i <;> simp
  rw [hv, map_add, map_smul, map_smul, hb, hb, smul_zero, smul_zero, add_zero]
  rfl

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q']
  [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- The bad points of a disc chart of `As` for a form represented by `0`. -/
def zvBad (φ : Form E sphere3) (i : Fin As.nd) : Set (ℝ × ℝ) :=
  {q | q ∈ zvD ∧ φ (sphere3.discPt (As.center i) (As.ε i) q) ≠ 0}

/-- **A form represented by `0` vanishes almost everywhere in every disc chart.** -/
lemma zvBad_null {φ : Form E sphere3}
    (hφ : IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) φ 0) (i : Fin As.nd) :
    volume (zvBad As φ i) = 0 := by
  have h1 : ∀ d k, ∀ᵐ q ∂cyl, formDiscRep As i d k φ q = 0 := fun d k =>
    ((hφ.1 i d k).symm.trans (val_zero_ae (k := 2) (hd := Neck.δ_nonneg δs h0s hmonos 0)))
  have h2 : ∀ᵐ q ∂cyl, ∀ d k, formDiscRep As i d k φ q = 0 := by
    rw [ae_all_iff]; intro d; rw [ae_all_iff]; exact h1 d
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at h2
  refine measure_mono_null (fun q hq => ?_) (ae_iff.1 h2)
  obtain ⟨hqD, hne⟩ := hq
  intro hP
  refine hne (eq_zero_of_formAt (u := fun _ => q') (z := As.center i)
    ((extChartAt 𝓘(ℝ, E2) (As.center i)).map_target ?_) (mem_extChartAt_source _) ?_)
  · exact (As.disc_chart i q hqD).1
  · refine zv_clm_eq_zero _ fun d k => ?_
    have := hP (zvD_strip hqD) d k
    simp only [formDiscRep] at this
    exact (mul_eq_zero.1 this).resolve_left (zv_discCut_ne hqD)

/-- Every point where `φ` does not vanish is a bad point of a disc chart of `As`. -/
lemma zv_cover {φ : Form E sphere3} {y : S2} (hy : φ y ≠ 0) :
    ∃ i q, q ∈ zvBad As φ i ∧ sphere3.discPt (As.center i) (As.ε i) q = y := by
  rcases As.cover y with ⟨i, q, hq, rfl⟩ | ⟨j, -⟩
  · exact ⟨i, q, ⟨by simp only [zvD, mem_ofPred_eq]; linarith, hy⟩, rfl⟩
  · exact (isEmpty_neck_of_nodes_empty rfl As).elim j

/-- **The transfer of null sets**: if `κ` recovers `p` from `g p` on `W`, and `κ` is
differentiable in the disc charts of `As`, then `φ ∘ g` vanishes a.e. on `W`. -/
theorem zv_transfer {φ : Form E sphere3}
    (hφ : IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) φ 0)
    {W : Set (ℝ × ℝ)} (g : ℝ × ℝ → S2) (κ : S2 → ℝ × ℝ) (Ω : Set S2)
    (hW : ∀ p ∈ W, κ (g p) = p ∧ g p ∈ Ω)
    (hd : ∀ i q, q ∈ zvD → sphere3.discPt (As.center i) (As.ε i) q ∈ Ω →
      DifferentiableAt ℝ (fun q => κ (sphere3.discPt (As.center i) (As.ε i) q)) q) :
    volume {p | p ∈ W ∧ φ (g p) ≠ 0} = 0 := by
  have hsub : {p | p ∈ W ∧ φ (g p) ≠ 0} ⊆ ⋃ i, (fun q => κ (sphere3.discPt (As.center i)
      (As.ε i) q)) '' (zvBad As φ i ∩ (sphere3.discPt (As.center i) (As.ε i)) ⁻¹' Ω) := by
    rintro p ⟨hpW, hp⟩
    obtain ⟨i, q, hq, hqy⟩ := zv_cover As hp
    obtain ⟨hκ, hΩ⟩ := hW p hpW
    refine mem_iUnion.2 ⟨i, q, ⟨hq, ?_⟩, ?_⟩
    · change sphere3.discPt (As.center i) (As.ε i) q ∈ Ω
      rw [hqy]; exact hΩ
    · change κ (sphere3.discPt (As.center i) (As.ε i) q) = p
      rw [hqy]; exact hκ
  refine measure_mono_null hsub (measure_iUnion_null fun i => ?_)
  refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
    (fun q hq => (hd i q hq.1.1 hq.2).differentiableWithinAt)
    (measure_mono_null inter_subset_left (zvBad_null As hφ i))

/-- The disc points of `As` depend smoothly on the strip coordinate. -/
lemma zv_mdiff_discPt (c : S2) (ε : ℝ) (q : ℝ × ℝ) :
    MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (sphere3.discPt c ε) q := by
  have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) c).symm
      (sphere3.place c ε q) := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓘(ℝ, E2)) (x := c)
      (z := sphere3.place c ε q) (by rw [S2_target]; trivial)
    rwa [modelWithCornersSelf_coe, range_id, mdifferentiableWithinAt_univ] at h
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E2) (sphere3.place c ε) q :=
    ((contDiff_place (X := sphere3) c ε).differentiable (by simp) q).mdifferentiableAt
  exact h1.comp q h2

/-- **The disc chart changes from `As` through `N⁻¹` and `ι` are differentiable.** -/
lemma zv_diff_disc (c' : S22) (ε' : ℝ) (ι : S2 → S22)
    (hι : ∀ y, MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) ι y)
    (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (c : S2) (ε : ℝ) (q : ℝ × ℝ)
    (hq : ι (N.symm (sphere3.discPt c ε q)) ∈ (extChartAt 𝓘(ℝ, E2) c').source) :
    DifferentiableAt ℝ (fun q => placeInv (X := twoSpheres) c' ε'
      (extChartAt 𝓘(ℝ, E2) c' (ι (N.symm (sphere3.discPt c ε q))))) q := by
  have h4 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (extChartAt 𝓘(ℝ, E2) c')
      (ι (N.symm (sphere3.discPt c ε q))) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source (I := 𝓘(ℝ, E2))])
  have h2 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm (sphere3.discPt c ε q) :=
    N.symm.contMDiff.mdifferentiableAt (by simp)
  have h := (h4.comp q ((hι _).comp q (h2.comp q (zv_mdiff_discPt c ε q))))
  rw [mdifferentiableAt_iff_differentiableAt] at h
  exact ((contDiff_placeInv (X := twoSpheres) c' ε').differentiable (by simp) _).comp q h

end Null

section Target

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

lemma zv_zyPi_inl {φ : Form E sphere3} {y : S2} (h : φ (t4kM a y) = 0) :
    zyPi a φ (Sum.inl y) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change Neck.F3 (zyB a y) • φ (t4kM a y) _ = 0
  rw [h]; simp

lemma zv_zyPi_inr {φ : Form E sphere3} {w : S2} (h : φ (t4kM a (t4kI a w)) = 0) :
    zyPi a φ (Sum.inr w) = 0 := by
  refine ContinuousLinearMap.ext fun v => ?_
  change Neck.F4 (zyB a (t4kI a w)) • φ (t4kM a (t4kI a w)) _ = 0
  rw [h]; simp

/-- The point of `S²` under a point of the two spheres. -/
def zvSide : S22 → S2 := Sum.elim id id

lemma zv_mdiff_inl (y : S2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inl S2 S2) y :=
  (ContMDiff.inl (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable (by simp) _

lemma zv_mdiff_inr (y : S2) : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (@Sum.inr S2 S2) y :=
  (ContMDiff.inr (I := 𝓘(ℝ, E2)) (M := S2) (M' := S2) (n := ∞)).mdifferentiable (by simp) _

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q₀ : Q}
  (A : SectionAtlas (E := E) twoSpheres (fun _ => q₀))
  {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q']
  [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

lemma zv_formAt_zero {u : twoSpheres.S → Q} {z y : twoSpheres.S} {ξ : Form E twoSpheres}
    (h : ξ y = 0) : formAt u z ξ y = 0 := by
  ext v; simp [formAt, h]

/-- The recovery of the strip coordinate of a disc chart of `A` through `ι` and `N`. -/
lemma zv_disc_recover (i : Fin A.nd) (ι : S2 → S22) (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞)
    {p : ℝ × ℝ} (hp : p ∈ zvD) {y : S2} (hy : twoSpheres.discPt (A.center i) (A.ε i) p = ι y) :
    placeInv (X := twoSpheres) (A.center i) (A.ε i)
        (extChartAt 𝓘(ℝ, E2) (A.center i) (ι (N.symm (N y)))) = p ∧
      ι (N.symm (N y)) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source := by
  have ht := (A.disc_chart i p hp).1
  rw [N.symm_apply_apply, ← hy]
  refine ⟨?_, (extChartAt 𝓘(ℝ, E2) (A.center i)).map_target ht⟩
  rw [NodalSurface.discPt, PartialEquiv.right_inv _ ht]
  exact placeInv_place _ (A.ε_pos i).ne' p

/-- **The disc representatives of `π̂_a φ` vanish** when `φ` is represented by `0`. -/
theorem zv_disc_null {φ : Form E sphere3}
    (hφ : IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) φ 0) (i : Fin A.nd)
    (d : Fin 2) (k : Fin (Module.finrank ℝ E)) :
    formDiscRep A i d k (zyPi a φ) =ᵐ[cyl] 0 := by
  set P := twoSpheres.discPt (A.center i) (A.ε i)
  set N₂ : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞ := (t4kI a).trans (t4kM a)
  have hl := zv_transfer As hφ (W := {p | p ∈ zvD ∧ ∃ y, P p = Sum.inl y})
    (fun p => t4kM a (zvSide (P p)))
    (fun y => placeInv (X := twoSpheres) (A.center i) (A.ε i)
      (extChartAt 𝓘(ℝ, E2) (A.center i) (Sum.inl ((t4kM a).symm y))))
    {y | Sum.inl ((t4kM a).symm y) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source}
    (fun p ⟨hp, y, hy⟩ => by
      have hs : zvSide (P p) = y := by rw [hy]; rfl
      simp only [hs]
      exact zv_disc_recover A i Sum.inl (t4kM a) hp hy)
    (fun j q _ hq => zv_diff_disc (A.center i) (A.ε i) Sum.inl zv_mdiff_inl (t4kM a) _ _ q hq)
  have hr := zv_transfer As hφ (W := {p | p ∈ zvD ∧ ∃ y, P p = Sum.inr y})
    (fun p => N₂ (zvSide (P p)))
    (fun y => placeInv (X := twoSpheres) (A.center i) (A.ε i)
      (extChartAt 𝓘(ℝ, E2) (A.center i) (Sum.inr (N₂.symm y))))
    {y | Sum.inr (N₂.symm y) ∈ (extChartAt 𝓘(ℝ, E2) (A.center i)).source}
    (fun p ⟨hp, y, hy⟩ => by
      have hs : zvSide (P p) = y := by rw [hy]; rfl
      simp only [hs]
      exact zv_disc_recover A i Sum.inr N₂ hp hy)
    (fun j q _ hq => zv_diff_disc (A.center i) (A.ε i) Sum.inr zv_mdiff_inr N₂ _ _ q hq)
  rw [cyl_eq_vol_restrict]
  refine ae_restrict_of_ae ?_
  refine ae_iff.2 ?_
  refine measure_mono_null (fun p hp => ?_) (measure_union_null hl hr)
  have hp' : discCut p * crd k (formAt (fun _ => q₀) (A.center i) (zyPi a φ) (P p)
      (EuclideanSpace.single d 1)) ≠ 0 := hp
  have hc : p ∈ zvD := zv_mem_zvD_of_discCut (left_ne_zero_of_mul hp')
  have hξ : zyPi a φ (P p) ≠ 0 := fun h => hp' (by rw [zv_formAt_zero h]; simp)
  rcases hP : P p with y | w
  · refine Or.inl ⟨⟨hc, y, hP⟩, fun h => hξ ?_⟩
    rw [hP]
    refine zv_zyPi_inl ?_
    have hs : zvSide (P p) = y := by rw [hP]; rfl
    simpa only [hs] using h
  · refine Or.inr ⟨⟨hc, w, hP⟩, fun h => hξ ?_⟩
    rw [hP]
    refine zv_zyPi_inr ?_
    have hs : zvSide (P p) = w := by rw [hP]; rfl
    have h' : φ (N₂ w) = 0 := by simpa only [hs] using h
    exact h'

end Target

/-! ## The neck charts -/

section Neck

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {a : ℂ}

/-- The inverse of the polar coordinates `e^{-2π(s + it)}` on the branch
`t ∈ (n - 1/2, n + 1/2)`. -/
def zvLP (n : ℝ) (w : ℂ) : ℝ × ℝ :=
  (-(Complex.log w).re / (2 * Real.pi), -(Complex.log w).im / (2 * Real.pi) + n)

lemma zv_LP {p : ℝ × ℝ} (n : ℤ) (h1 : -1 / 2 < p.2 - n) (h2 : p.2 - n < 1 / 2) :
    zvLP n (expPolar p) = p ∧ expPolar p ∈ Complex.slitPlane := by
  obtain ⟨s, t⟩ := p
  have hπ := Real.pi_pos
  have he : expPolar (s, t) =
      Complex.exp (-2 * Real.pi * ((s : ℂ) + ((t - n : ℝ) : ℂ) * Complex.I)) := by
    have := expPolar_add_int s (t - n) n
    rw [show t - (n : ℝ) + n = t by ring] at this
    rw [this]; rfl
  set z : ℂ := -2 * Real.pi * ((s : ℂ) + ((t - n : ℝ) : ℂ) * Complex.I) with hz
  have hre : z.re = -2 * Real.pi * s := by simp [hz]
  have him : z.im = -2 * Real.pi * (t - n) := by simp [hz]
  have h1' : -Real.pi < z.im := by rw [him]; simp only at h1 h2; nlinarith
  have h2' : z.im < Real.pi := by rw [him]; simp only at h1 h2; nlinarith
  have hlog : Complex.log (expPolar (s, t)) = z := by rw [he]; exact Complex.log_exp h1' h2'.le
  refine ⟨?_, ?_⟩
  · rw [zvLP, hlog, hre, him]
    ext
    · change -(-2 * Real.pi * s) / (2 * Real.pi) = s
      field_simp
    · change -(-2 * Real.pi * (t - n)) / (2 * Real.pi) + n = t
      field_simp; ring
  · refine Complex.mem_slitPlane_iff_arg.2 ⟨?_, ?_⟩
    · rw [← Complex.log_im, hlog]; exact h2'.ne
    · rw [he]; exact Complex.exp_ne_zero _

lemma zv_diff_neck (n : ℝ) (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) (c : S2) (ε : ℝ)
    (q : ℝ × ℝ) (h1 : N.symm (sphere3.discPt c ε q) ≠ -pt 2)
    (h2 : nodeU_chart (N.symm (sphere3.discPt c ε q)) ∈ Complex.slitPlane) :
    DifferentiableAt ℝ (fun q => zvLP n (nodeU_chart (N.symm (sphere3.discPt c ε q)))) q := by
  have hχ : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, ℂ) nodeU_chart (N.symm (sphere3.discPt c ε q)) :=
    (holChart_holo (-1) _ _ ((nodeSa_mem_chi_source_iff _).2 h1)).1
  have h2' : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) N.symm (sphere3.discPt c ε q) :=
    N.symm.contMDiff.mdifferentiableAt (by simp)
  have h := hχ.comp q (h2'.comp q (zv_mdiff_discPt c ε q))
  rw [mdifferentiableAt_iff_differentiableAt] at h
  have hlog : DifferentiableAt ℝ Complex.log (nodeU_chart (N.symm (sphere3.discPt c ε q))) :=
    (Complex.differentiableAt_log h2).restrictScalars ℝ
  have hre : DifferentiableAt ℝ (fun w => (Complex.log w).re)
      (nodeU_chart (N.symm (sphere3.discPt c ε q))) :=
    Complex.reCLM.differentiableAt.comp _ hlog
  have him : DifferentiableAt ℝ (fun w => (Complex.log w).im)
      (nodeU_chart (N.symm (sphere3.discPt c ε q))) :=
    Complex.imCLM.differentiableAt.comp _ hlog
  have hg : DifferentiableAt ℝ (zvLP n) (nodeU_chart (N.symm (sphere3.discPt c ε q))) :=
    have h1 : DifferentiableAt ℝ (fun w => -(Complex.log w).re / (2 * Real.pi))
        (nodeU_chart (N.symm (sphere3.discPt c ε q))) := by
      simpa only [div_eq_mul_inv, Pi.neg_apply] using hre.neg.mul_const (2 * Real.pi)⁻¹
    have h2 : DifferentiableAt ℝ (fun w => -(Complex.log w).im / (2 * Real.pi) + n)
        (nodeU_chart (N.symm (sphere3.discPt c ε q))) := by
      simpa only [div_eq_mul_inv, Pi.neg_apply] using
        (him.neg.mul_const (2 * Real.pi)⁻¹).add_const (n : ℝ)
    h1.prodMk h2
  exact hg.comp q h

variable {Q' : Type} [TopologicalSpace Q'] [ChartedSpace E Q']
  [IsManifold 𝓘(ℝ, E) ∞ Q'] {q' : Q'} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  {δs : ℕ → ℝ} {h0s : 0 ≤ δs 0} {hmonos : StrictMono δs}

/-- **`φ ∘ N ∘ σ` vanishes a.e. on the cylinder** off the line `t = 1/2`. -/
theorem zv_neck_side {φ : Form E sphere3}
    (hφ : IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) φ 0)
    (N : Diffeomorph 𝓘(ℝ, E2) 𝓘(ℝ, E2) S2 S2 ∞) :
    volume {p : ℝ × ℝ | p ∈ (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) ∧ p.2 ≠ 1 / 2 ∧
      φ (N (zyPS p)) ≠ 0} = 0 := by
  have hn : ∀ n : ℤ, volume {p : ℝ × ℝ | p ∈ {p : ℝ × ℝ | -1 / 2 < p.2 - n ∧ p.2 - n < 1 / 2} ∧
      φ (N (zyPS p)) ≠ 0} = 0 := fun n =>
    zv_transfer As hφ (fun p => N (zyPS p)) (fun y => zvLP n (nodeU_chart (N.symm y)))
      {y | N.symm y ≠ -pt 2 ∧ nodeU_chart (N.symm y) ∈ Complex.slitPlane}
      (fun p hp => by
        obtain ⟨h1, h2⟩ := zv_LP n hp.1 hp.2
        have hNN : N.symm (N (zyPS p)) = zyPS p := N.symm_apply_apply _
        change zvLP n (nodeU_chart (N.symm (N (zyPS p)))) = p ∧ (N.symm (N (zyPS p)) ≠ -pt 2 ∧
          nodeU_chart (N.symm (N (zyPS p))) ∈ Complex.slitPlane)
        rw [hNN, zyPS_chi]
        exact ⟨h1, zyPS_ne_neg p, h2⟩)
      (fun i q _ hq => zv_diff_neck n N _ _ q hq.1 hq.2)
  refine measure_mono_null (fun p ⟨⟨_, h0, h1⟩, hh, hφp⟩ => ?_) (measure_union_null (hn 0) (hn 1))
  rcases lt_or_gt_of_ne hh with h | h
  · exact Or.inl ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, hφp⟩
  · exact Or.inr ⟨⟨by push_cast; linarith, by push_cast; linarith⟩, hφp⟩

variable {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q] {q₀ : Q}
  (A : SectionAtlas (E := E) twoSpheres (fun _ => q₀))

lemma zv_line_null : volume {p : ℝ × ℝ | p.2 = 1 / 2} = 0 := by
  have : {p : ℝ × ℝ | p.2 = 1 / 2} = univ ×ˢ {(1 / 2 : ℝ)} := by ext p; simp
  rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- **The neck representatives of `π̂_a φ` vanish** when `φ` is represented by `0`. -/
theorem zv_neck_null (hA : IsStdNeck A) {φ : Form E sphere3}
    (hφ : IsFormRep (A := As) (δ := δs) (h0 := h0s) (hmono := hmonos) φ 0) (j : Fin A.nn)
    (k : Fin (Module.finrank ℝ E)) :
    formNeckRep A j k (zyPi a φ) =ᵐ[cyl] 0 := by
  have hM : MeasurableSet (univ ×ˢ Ioc (0 : ℝ) 1 : Set (ℝ × ℝ)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  rw [cyl_eq_vol_restrict]
  refine (ae_restrict_iff' hM).2 (ae_iff.2 ?_)
  refine measure_mono_null (fun p hp => ?_) (measure_union_null zv_line_null
    (measure_union_null (zv_neck_side As hφ (t4kM a))
      (zv_neck_side As hφ ((t4kI a).trans (t4kM a)))))
  simp only [Classical.not_imp] at hp
  obtain ⟨hst, hp'⟩ := hp
  have hξ : zyPi a φ (twoSpheres.polar (A.hol j) p) ≠ 0 := fun h => hp' (by
    have e : twoSpheres.formInPolar (fun _ => q₀) (zyPi a φ) (A.hol j) (A.node j) p = 0 := by
      unfold NodalSurface.formInPolar; rw [h]; exact map_zero _
    simp only [formNeckRep, e, map_zero, mul_zero, Pi.zero_apply])
  by_cases hh : p.2 = 1 / 2
  · exact Or.inl hh
  refine Or.inr ?_
  rcases A.node_cases j with hn | hn
  · have hpol : twoSpheres.polar (A.hol j) p = Sum.inl (zyPS p) := by rw [hA j, hn]; rfl
    rw [hpol] at hξ
    exact Or.inl ⟨hst, hh, fun h => hξ (zv_zyPi_inl h)⟩
  · have hpol : twoSpheres.polar (A.hol j) p = Sum.inr (zyPS p) := by rw [hA j, hn]; rfl
    rw [hpol] at hξ
    exact Or.inr ⟨hst, hh, fun h => hξ (zv_zyPi_inr h)⟩

end Neck

/-! ## `T4zyNull` -/

section Main

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma zv_isFormRep_zero_of {Q : Type} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] {m : ℕ} {X : NodalSurface m} {u : X.S → Q}
    {A : SectionAtlas (E := E) X u} {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}
    {ξ : Form E X} (h1 : ∀ i d k, formDiscRep A i d k ξ =ᵐ[cyl] 0)
    (h2 : ∀ j k, formNeckRep A j k ξ =ᵐ[cyl] 0) :
    IsFormRep (A := A) (δ := δ) (h0 := h0) (hmono := hmono) ξ 0 := by
  refine ⟨fun i d k => ?_, fun j k => ?_⟩
  · filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0), h1 i d k]
      with p hp hq
    rw [show fDiscBlock (0 : (fibreBlocks A δ h0 hmono) 0) i d k = 0 from rfl, hp, hq]
  · filter_upwards [val_zero_ae (k := 2) (hd := Neck.δ_nonneg δ h0 hmono 0), h2 j k]
      with p hp hq
    rw [show fNeckBlock (0 : (fibreBlocks A δ h0 hmono) 0) j k = 0 from rfl, hp, hq]

variable (L : TorusLattice E) {J₀ : E →L[ℝ] E} (hsq : J₀.comp J₀ = -ContinuousLinearMap.id ℝ E)
  {q' : TorusQ L} (As : SectionAtlas (E := E) sphere3 (fun _ => q'))
  (δs : ℕ → ℝ) (h0s : 0 ≤ δs 0) (hmonos : StrictMono δs) {N : ℕ} (c₀ : T4gNode L)
  (qs : Fin N → TorusQ L)

/-- **`T4zyNull` holds**: the transfer of null representatives through `M_{c(a)}`, `I_a` and
the charts. -/
theorem t4zv_null : T4zyNull L hsq As δs h0s hmonos c₀ qs := by
  intro _ _ _ φ hφ
  exact zv_isFormRep_zero_of (fun i d k => zv_disc_null c₀.A As hφ i d k)
    (fun j k => zv_neck_null As (δs := δs) (h0s := h0s) (hmonos := hmonos) c₀.A c₀.hA hφ j k)

end Main

end GWMemoir

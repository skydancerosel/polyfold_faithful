import GWMemoir.General.GenusGluing

/-!
# The arithmetic genus of a glued surface

Memoir, Section 2.1 (the arithmetic genus `g_a = 1 + #D + Σ_C (g(C) - 1)` of a noded surface and the
glued surfaces `S_a`).  We prove by a direct computation of the first cohomology that the arithmetic
genus does not change under gluing, for every noded surface, every small disk structure and all
gluing constants; stability is not used.

Let `n` be the number of the glued nodal pairs, `H(S)` the first cohomology and `b₀` the number of
the components.  The classes on `S_a` which are related to classes on `S` are those which are exact
on the necks; they form the orthogonal complement of the space `I` of the classes with given jumps,
and `I` has the dimension `n - b₀(S) + b₀(S_a)`.  By duality `dim H(S_a) = dim H(S) + 2 dim I`, and
`2 g_a = 2 + 2 #D + dim H - 2 b₀` is the same for both surfaces.

## Main results

* `exists_neck_form`: a smooth closed form dual to the core circle of a neck.
* `finrank_firstCohomology_glued`: `dim H(S_a) = dim H(S) + 2 dim I`.
* `finrank_jumpClasses`: `dim I + b₀(S) = n + b₀(S_a)`.
* **`arithGenus_gluedC`**: the arithmetic genus of the glued surface is that of `S`.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric Module

noncomputable section

namespace GWMemoir.General

variable {m : ℕ} {X : NodalSurface m}

namespace SmallDiskStructure

variable {𝒟 : SmallDiskStructure X} {c : PlumbingPar X} {p q : X.S} {x : nodalPts X}

/-! ## 1. The form dual to the core circle of a neck -/

lemma proj_mem_annulus (hp : p ∈ 𝒟.dom c) (hx : p ∈ 𝒟.disk x 1) :
    𝒟.proj c p ∈ (𝒟.annulusChart c x).source := by
  rw [annulusChart_source]; exact ⟨p, ⟨hp, hx⟩, rfl⟩

lemma relAt_partner (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.dom c) (hx : p ∈ 𝒟.disk (partner x) 1) :
    ∃ q, 𝒟.RelAt c x q p := by
  have h0' : c.at' (partner x) ≠ 0 := by rwa [c.at_partner]
  have h1 := (relAt_trans h0' hx ((mem_dom_iff (disk_subset_cdisk _ _ hx)).1 hp h0')).symm
  rw [partner_partner] at h1
  exact ⟨_, h1⟩

lemma proj_mem_annulus_partner (h0 : c.at' x ≠ 0) (hp : p ∈ 𝒟.dom c)
    (hx : p ∈ 𝒟.disk (partner x) 1) : 𝒟.proj c p ∈ (𝒟.annulusChart c x).source := by
  obtain ⟨q, hq⟩ := relAt_partner h0 hp hx
  rw [← hq.proj_eq]; exact proj_mem_annulus hq.mem_dom hq.2.1

lemma mem_disk_of_proj_mem (hp : p ∈ 𝒟.dom c) (h : 𝒟.proj c p ∈ (𝒟.annulusChart c x).source) :
    p ∈ 𝒟.disk x 1 ∨ p ∈ 𝒟.disk (partner x) 1 := by
  rw [annulusChart_source] at h
  obtain ⟨q, ⟨hq, hqx⟩, e⟩ := h
  rcases (proj_eq_iff hq hp).1 e with rfl | ⟨y, hy⟩
  · exact Or.inl hqx
  · obtain rfl : y = x := eq_of_mem (disk_subset_cdisk _ _ hy.2.1) (disk_subset_cdisk _ _ hqx)
    exact Or.inr hy.2.2.1

open Classical in
/-- **A closed form dual to the core circle of a neck**: a smooth closed form in the class of
`-jumpClass`, which pairs to `0` with a closed form if and only if the latter is exact on the neck. -/
theorem exists_neck_form (N : GluedPair c) :
    ∃ B : (𝒟.gluedSurf c).S → (𝒟.gluedSurf c).S → ℝ, SmoothCocycle (X := 𝒟.gluedSurf c) B ∧
      (∃ w : 𝒟.Glued c → ℝ, ∀ ζ η, B ζ η = w η - (𝒟.jumpClass c (Pi.single N 1)).1 ζ η) ∧
      ∀ F : (𝒟.gluedSurf c).S → (𝒟.gluedSurf c).S → ℝ, SmoothCocycle (X := 𝒟.gluedSurf c) F →
        (pairForms (X := 𝒟.gluedSurf c) (formOf B) (formOf F) = 0 ↔
          ∃ G : 𝒟.Glued c → ℝ, ∀ ζ ∈ (𝒟.annulusChart c (pairPt N)).source, ∀ᶠ η in 𝓝 ζ,
            F ζ η - G η = F ζ ζ - G ζ) := by
  set x := pairPt N with hx
  have h0 : c.at' x ≠ 0 := pairPt_ne_zero N
  set φ := 𝒟.annulusChart c x with hφd
  have hφ : P1soHolChart (𝒟.gluedSurf c) φ := annulusChart_hol 𝒟.agreesOn_j
  set r := ‖c.at' x‖ with hrd
  have hr : 0 < r := norm_pos_iff.2 h0
  have hl : Real.log r < 0 := Real.log_neg hr (c.norm_lt x)
  set s₁ := 2 / 3 * Real.log r with hs₁
  set s₂ := 1 / 3 * Real.log r with hs₂
  obtain ⟨b, hb, hb0, hb1, hbd, hbs, hbp⟩ := exists_neck_profile (s₁ := s₁) (s₂ := s₂)
    (by rw [hs₁, hs₂]; linarith)
  let w : 𝒟.Glued c → ℝ := fun ζ => if ζ ∈ φ.source then b (Real.log ‖φ ζ‖) else 0
  let J : GluedPair c → ℝ := Pi.single N 1
  let B : 𝒟.Glued c → 𝒟.Glued c → ℝ := fun ζ η => w η - (𝒟.jumpClass c J).1 ζ η
  have hBc : P1utCo B := fun ζ => by
    filter_upwards [(𝒟.jumpClass c J).2 ζ] with η h1
    filter_upwards [h1] with ξ h2
    simp only [B]; linarith
  -- on the neck
  have hin : ∀ ζ ∈ φ.source, ∀ᶠ η in 𝓝 ζ,
      B ζ η - b (Real.log ‖φ η‖) = B ζ ζ - b (Real.log ‖φ ζ‖) := fun ζ hζ => by
    have hζ' := hζ
    rw [hφd, annulusChart_source] at hζ'
    obtain ⟨p, ⟨hp, hpx⟩, rfl⟩ := hζ'
    refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
    filter_upwards [jumpClass_proj J hp, (isOpen_dom.inter (isOpen_disk x 1)).mem_nhds ⟨hp, hpx⟩]
      with q h1 h2
    have h3 : 𝒟.proj c q ∈ φ.source := proj_mem_annulus h2.1 h2.2
    rw [jumpFunction_of_mem J N h2.2, jumpFunction_of_mem J N hpx] at h1
    change (if 𝒟.proj c q ∈ φ.source then b (Real.log ‖φ (𝒟.proj c q)‖) else 0) -
      (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c q) - b (Real.log ‖φ (𝒟.proj c q)‖) =
      (if 𝒟.proj c p ∈ φ.source then b (Real.log ‖φ (𝒟.proj c p)‖) else 0) -
      (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c p) - b (Real.log ‖φ (𝒟.proj c p)‖)
    rw [if_pos h3, if_pos hζ]
    linarith
  -- off the neck
  have hout : ∀ ζ ∉ φ.source, ∀ᶠ η in 𝓝 ζ, B ζ η = B ζ ζ := fun ζ hζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
    have hp1 : p ∉ 𝒟.disk x 1 := fun h => hζ (proj_mem_annulus hp h)
    have hp2 : p ∉ 𝒟.disk (partner x) 1 := fun h => hζ (proj_mem_annulus_partner h0 hp h)
    have e1 : Real.exp s₂ < 1 := Real.exp_lt_one_iff.2 (by rw [hs₂]; linarith)
    have e2 : Real.exp (Real.log r - s₁) < 1 := Real.exp_lt_one_iff.2 (by rw [hs₁]; linarith)
    have key : ∀ᶠ q in 𝓝 p, w (𝒟.proj c q) = 𝒟.jumpFunction J q := by
      filter_upwards [isOpen_dom.mem_nhds hp,
        (isClosed_cdisk (𝒟 := 𝒟) x e1.le).isOpen_compl.mem_nhds fun h => hp1 (cdisk_subset_disk e1 h),
        (isClosed_cdisk (𝒟 := 𝒟) (partner x) e2.le).isOpen_compl.mem_nhds
          fun h => hp2 (cdisk_subset_disk e2 h)] with q hq h1 h2
      by_cases hq1 : q ∈ 𝒟.disk x 1
      · have h3 : Real.exp s₂ < ‖𝒟.chart x q‖ := not_le.1 fun h => h1 ⟨hq1.1, h⟩
        change (if _ then _ else _) = _
        rw [if_pos (proj_mem_annulus hq hq1), jumpFunction_of_mem J N hq1, hφd,
          annulusChart_proj hq hq1, hb1 _ ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans h3)).2 h3).le]
        change (1 : ℝ) = (Pi.single N 1 : GluedPair c → ℝ) N
        rw [Pi.single_eq_same]
      · by_cases hq2 : q ∈ 𝒟.disk (partner x) 1
        · have h3 : Real.exp (Real.log r - s₁) < ‖𝒟.chart (partner x) q‖ :=
            not_le.1 fun h => h2 ⟨hq2.1, h⟩
          have h3' := (Real.exp_pos _).trans h3
          obtain ⟨q', hr'⟩ := relAt_partner h0 hq hq2
          have h4 : 0 < ‖𝒟.chart x q'‖ := norm_pos_iff.2 hr'.chart_ne_zero
          have h5 : Real.log r = Real.log ‖𝒟.chart x q'‖ + Real.log ‖𝒟.chart (partner x) q‖ := by
            rw [← Real.log_mul h4.ne' h3'.ne', ← norm_mul, hr'.2.2.2]
          have h6 := (Real.lt_log_iff_exp_lt h3').2 h3
          change (if _ then _ else _) = _
          rw [if_pos (proj_mem_annulus_partner h0 hq hq2), jumpFunction_partner J N hq2, hφd,
            ← hr'.proj_eq, annulusChart_proj hr'.mem_dom hr'.2.1, hb0 _ (by linarith)]
        · have h3 : 𝒟.proj c q ∉ φ.source := fun h =>
            (mem_disk_of_proj_mem hq h).elim hq1 hq2
          change (if _ then _ else _) = _
          rw [if_neg h3]
          by_cases H : ∃ M : GluedPair c, q ∈ 𝒟.disk (pairPt M) 1
          · obtain ⟨M, hM⟩ := H
            rw [jumpFunction_of_mem J M hM]
            have hMN : M ≠ N := fun h => hq1 (by rw [hx, ← h]; exact hM)
            change (0 : ℝ) = (Pi.single N 1 : GluedPair c → ℝ) M
            rw [Pi.single_eq_of_ne hMN]
          · exact (jumpFunction_of_notMem J fun M hM => H ⟨M, hM⟩).symm
    refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
    filter_upwards [key, jumpClass_proj J hp] with q h1 h2
    have h3 := key.self_of_nhds
    change w (𝒟.proj c q) - (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c q) =
      w (𝒟.proj c p) - (𝒟.jumpClass c J).1 (𝒟.proj c p) (𝒟.proj c p)
    rw [h1, h3]; linarith
  have h0' : ∀ ζ ∈ φ.source, φ ζ ≠ 0 := fun ζ hζ h1 => by
    have h2 := φ.map_source hζ
    rw [h1, hφd, annulusChart_target h0] at h2
    have h3 : r < ‖(0 : ℂ)‖ := h2.1
    rw [norm_zero] at h3; linarith
  have hBs : SmoothCocycle (X := 𝒟.gluedSurf c) B := ⟨hBc, fun ζ => by
    by_cases hζ : ζ ∈ φ.source
    · have h1 : ContDiffAt ℝ ∞ (fun z : ℂ => b (Real.log ‖z‖)) (φ ζ) :=
        hb.contDiffAt.comp _ ((contDiffAt_norm ℝ (h0' ζ hζ)).log (norm_ne_zero_iff.2 (h0' ζ hζ)))
      have h2 := (h1.contMDiffAt.comp ζ (hφ.smooth ζ hζ)).add
        (contMDiffAt_const (c := B ζ ζ - b (Real.log ‖φ ζ‖)))
      refine h2.congr_of_eventuallyEq ?_
      filter_upwards [hin ζ hζ] with η h3
      change B ζ η = b (Real.log ‖φ η‖) + (B ζ ζ - b (Real.log ‖φ ζ‖))
      linarith
    · exact (contMDiffAt_const (c := B ζ ζ)).congr_of_eventuallyEq (hout ζ hζ)⟩
  refine ⟨B, hBs, ⟨w, fun _ _ => rfl⟩, fun F hF => ?_⟩
  refine pairForms_neck_eq_zero_iff (X := 𝒟.gluedSurf c) hφ hr (s₁ := s₁) (s₂ := s₂)
    (s₀ := (s₁ + s₂) / 2) (by rw [hs₁]; linarith) (by rw [hs₂]; linarith)
    (by rw [hs₁, hs₂]; linarith) (by rw [hs₁, hs₂]; linarith) (annulusChart_target h0) hb hbd hbs hbp
    hBs (fun ζ hζ => ?_) (fun ζ hζ => differential_eq_of_sub (X := 𝒟.gluedSurf c) (hin ζ hζ)) hF
  have h1 : formOf (X := 𝒟.gluedSurf c) B ζ = differential (X := 𝒟.gluedSurf c) (fun _ => (0 : ℝ)) ζ :=
    differential_eq_of_sub (X := 𝒟.gluedSurf c) (by
      filter_upwards [hout ζ hζ] with η h2; rw [h2])
  rw [h1]
  exact mfderiv_const

/-! ## 2. The dimension of the cohomology of the glued surface -/

variable (𝒟 c) in
/-- The class with given jumps. -/
def jumpMap : (GluedPair c → ℝ) →ₗ[ℝ] FirstCohomology (𝒟.gluedSurf c) :=
  (cohomologyClass (𝒟.gluedSurf c)).comp (𝒟.jumpClass c)

variable (𝒟 c) in
/-- **The relation between the cohomology of `S_a` and that of `S`.** -/
def cohomologyRelation : Submodule ℝ (FirstCohomology (𝒟.gluedSurf c) × FirstCohomology X) where
  carrier := {v | ∃ (F : cocycles (𝒟.gluedSurf c).S) (f : cocycles X.S), 𝒟.PullsBackTo c F.1 f.1 ∧
    cohomologyClass _ F = v.1 ∧ cohomologyClass _ f = v.2}
  zero_mem' := ⟨0, 0, ⟨fun _ => 0, fun _ _ => Eventually.of_forall fun _ => rfl⟩,
    map_zero _, map_zero _⟩
  add_mem' := by
    rintro v w ⟨F, f, ⟨g, hg⟩, h1, h2⟩ ⟨F', f', ⟨g', hg'⟩, h1', h2'⟩
    refine ⟨F + F', f + f', ⟨fun p => g p + g' p, fun p hp => ?_⟩, by rw [map_add, h1, h1']; rfl,
      by rw [map_add, h2, h2']; rfl⟩
    filter_upwards [hg p hp, hg' p hp] with q e1 e2
    change (F.1 _ _ + F'.1 _ _) - (f.1 p q + f'.1 p q) - (g q + g' q) =
      (F.1 _ _ + F'.1 _ _) - (f.1 p p + f'.1 p p) - (g p + g' p)
    linarith
  smul_mem' := by
    rintro a v ⟨F, f, ⟨g, hg⟩, h1, h2⟩
    refine ⟨a • F, a • f, ⟨fun p => a * g p, fun p hp => ?_⟩, by rw [map_smul, h1]; rfl,
      by rw [map_smul, h2]; rfl⟩
    filter_upwards [hg p hp] with q e1
    change a * F.1 _ _ - a * f.1 p q - a * g q = a * F.1 _ _ - a * f.1 p p - a * g p
    linear_combination a * e1

lemma mem_cohomologyRelation {v : FirstCohomology (𝒟.gluedSurf c) × FirstCohomology X} :
    v ∈ 𝒟.cohomologyRelation c ↔ ∃ (F : cocycles (𝒟.gluedSurf c).S) (f : cocycles X.S),
      𝒟.PullsBackTo c F.1 f.1 ∧ cohomologyClass _ F = v.1 ∧ cohomologyClass _ f = v.2 := Iff.rfl

/-- The class with given jumps are those related to `0`. -/
lemma mem_range_jumpMap_iff (a : FirstCohomology (𝒟.gluedSurf c)) :
    a ∈ LinearMap.range (𝒟.jumpMap c) ↔ (a, (0 : FirstCohomology X)) ∈ 𝒟.cohomologyRelation c := by
  rw [mem_cohomologyRelation]
  constructor
  · rintro ⟨J, rfl⟩
    exact ⟨𝒟.jumpClass c J, 0, pullsBackTo_jumpClass J, rfl, map_zero _⟩
  · rintro ⟨F, f, ⟨g, hg⟩, rfl, h2⟩
    obtain ⟨G, hG⟩ := cohomologyClass_eq_zero.1 h2
    obtain ⟨J, G', hG'⟩ := exists_jumpClass_of_pullsBackTo_zero (𝒟 := 𝒟) (c := c) (F := F.1)
      ⟨fun p => g p + G p, fun p hp => by
        filter_upwards [hg p hp, hG p] with q e1 e2
        simp only [id] at e2
        linarith⟩
    refine ⟨J, ?_⟩
    change cohomologyClass _ (𝒟.jumpClass c J) = cohomologyClass _ F
    refine (sub_eq_zero.1 ?_).symm
    rw [← map_sub]
    exact cohomologyClass_eq_zero.2 ⟨G', hG'⟩

/-- **The classes which are related to classes on `S`** are those orthogonal to the classes with
given jumps. -/
lemma mem_orthogonal_iff_related {β : LinearMap.BilinForm ℝ (FirstCohomology (𝒟.gluedSurf c))}
    (hβ : ∀ F G : smoothCocycles (𝒟.gluedSurf c), β (cohomologyClass _ F.1) (cohomologyClass _ G.1) =
      pairForms (formOf F.1.1) (formOf G.1.1)) (a : FirstCohomology (𝒟.gluedSurf c)) :
    a ∈ β.orthogonal (LinearMap.range (𝒟.jumpMap c)) ↔
      ∃ b : FirstCohomology X, (a, b) ∈ 𝒟.cohomologyRelation c := by
  classical
  obtain ⟨F, rfl⟩ := exists_smooth_class a
  -- the condition for one pair
  have key : ∀ N : GluedPair c, β (𝒟.jumpMap c (Pi.single N 1)) (cohomologyClass _ F.1) = 0 ↔
      ∃ G : 𝒟.Glued c → ℝ, ∀ ζ ∈ (𝒟.annulusChart c (pairPt N)).source, ∀ᶠ η in 𝓝 ζ,
        F.1.1 ζ η - G η = F.1.1 ζ ζ - G ζ := fun N => by
    obtain ⟨B, hB, ⟨w, hw⟩, h1⟩ := exists_neck_form (𝒟 := 𝒟) N
    rw [← h1 F.1.1 F.2, ← hβ ⟨⟨B, hB.1⟩, hB⟩ F]
    have h2 : 𝒟.jumpMap c (Pi.single N 1) =
        -cohomologyClass (𝒟.gluedSurf c) (⟨B, hB.1⟩ : cocycles (𝒟.gluedSurf c).S) := by
      rw [eq_neg_iff_add_eq_zero]
      change cohomologyClass _ (𝒟.jumpClass c (Pi.single N 1)) + _ = 0
      rw [← map_add]
      refine cohomologyClass_eq_zero.2 ⟨w, fun ζ => Eventually.of_forall fun η => ?_⟩
      change w η - ((𝒟.jumpClass c (Pi.single N 1)).1 ζ η + B ζ η) =
        w ζ - ((𝒟.jumpClass c (Pi.single N 1)).1 ζ ζ + B ζ ζ)
      rw [hw, hw]; ring
    rw [h2, map_neg, LinearMap.neg_apply, neg_eq_zero]
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h
    have h1 := fun N => (key N).1 (h _ ⟨Pi.single N 1, rfl⟩)
    obtain ⟨f, hf, hr⟩ := exists_form_of_exact_on_necks (𝒟 := 𝒟) (c := c) F.1.2 fun x h0 => by
      obtain ⟨N, hN⟩ := exists_pairPt h0
      obtain ⟨G, hG⟩ := h1 N
      refine ⟨fun p => G (𝒟.proj c p), fun p hp => ?_⟩
      refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp.1).1 (hG _ ?_)
      rcases hN with rfl | rfl
      · exact proj_mem_annulus hp.1 hp.2
      · exact proj_mem_annulus_partner (pairPt_ne_zero N) hp.1 hp.2
    exact ⟨cohomologyClass _ ⟨f, hf⟩, F.1, ⟨f, hf⟩, hr, rfl, rfl⟩
  · rintro ⟨b, F₁, f, hr, h1, -⟩
    have h1' : cohomologyClass _ F₁ = cohomologyClass _ F.1 := h1
    rw [← sub_eq_zero, ← map_sub] at h1'
    obtain ⟨G₁, hG₁⟩ := cohomologyClass_eq_zero.1 h1'
    let ℓ : (GluedPair c → ℝ) →ₗ[ℝ] ℝ := (β.flip (cohomologyClass _ F.1)).comp (𝒟.jumpMap c)
    have hℓ : ℓ = 0 := (Pi.basisFun ℝ (GluedPair c)).ext fun N => by
      rw [Pi.basisFun_apply]
      refine (key N).2 ?_
      obtain ⟨G, hG⟩ := exact_on_neck_of_pullsBackTo f.2 hr (pairPt N)
      refine ⟨fun ζ => G ζ - G₁ ζ, fun ζ hζ => ?_⟩
      filter_upwards [hG ζ hζ, hG₁ ζ] with η e1 e2
      change G₁ η - (F₁.1 ζ η - F.1.1 ζ η) = G₁ ζ - (F₁.1 ζ ζ - F.1.1 ζ ζ) at e2
      linarith
    rintro _ ⟨J, rfl⟩
    exact LinearMap.congr_fun hℓ J

/-- **`dim H(S_a) = dim H(S) + 2 dim I`**, `I` the space of the classes with given jumps. -/
theorem finrank_firstCohomology_glued :
    finrank ℝ (FirstCohomology (𝒟.gluedSurf c)) =
      finrank ℝ (FirstCohomology X) + 2 * finrank ℝ (LinearMap.range (𝒟.jumpMap c)) := by
  have hfin : FiniteDimensional ℝ (FirstCohomology (𝒟.gluedSurf c)) :=
    finite_firstCohomology _
  obtain ⟨β, h1, h2, h3⟩ := exists_cohomologyPairing (𝒟.gluedSurf c)
  have h4 := finrank_of_relation (𝒟.cohomologyRelation c)
    (β.orthogonal (LinearMap.range (𝒟.jumpMap c))) (LinearMap.range (𝒟.jumpMap c)) ?_
    (mem_orthogonal_iff_related h3) ?_ mem_range_jumpMap_iff
  · have h5 := LinearMap.BilinForm.finrank_orthogonal h1 (LinearMap.range (𝒟.jumpMap c))
    have h6 := Submodule.finrank_le (LinearMap.range (𝒟.jumpMap c))
    omega
  · rintro b ⟨F, f, hr, hF, rfl⟩
    exact cohomologyClass_eq_zero.2 (hr.exact f.2 (cohomologyClass_eq_zero.1 hF))
  · intro b
    obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ b
    obtain ⟨F, hF, hr⟩ := exists_glued_form (𝒟 := 𝒟) (c := c) f.2
    exact ⟨cohomologyClass _ ⟨F, hF⟩, ⟨F, hF⟩, f, hr, rfl, rfl⟩

/-! ## 3. The classes with given jumps -/

variable (c) in
/-- The jumps `e(x) - e(x')` of a locally constant function. -/
def jumpsOf : locallyConstantFunctions X.S →ₗ[ℝ] (GluedPair c → ℝ) where
  toFun e N := e.1 (pairPt N).1 - e.1 (partner (pairPt N)).1
  map_add' e e' := by
    funext N
    change (e.1 _ + e'.1 _) - (e.1 _ + e'.1 _) = (e.1 _ - e.1 _) + (e'.1 _ - e'.1 _)
    ring
  map_smul' a e := by
    funext N
    change a * e.1 _ - a * e.1 _ = a * (e.1 _ - e.1 _)
    ring

lemma ker_jumpMap : LinearMap.ker (𝒟.jumpMap c) = LinearMap.range (jumpsOf c) := by
  ext J
  rw [LinearMap.mem_ker]
  refine cohomologyClass_eq_zero.trans ((jumpClass_exact_iff (𝒟 := 𝒟) J).trans ?_)
  constructor
  · rintro ⟨e, he, h⟩; exact ⟨⟨e, he⟩, funext h⟩
  · rintro ⟨e, rfl⟩; exact ⟨e.1, e.2, fun _ => rfl⟩

/-- A locally constant function on `S` without jumps takes the same value at identified points. -/
lemma eq_of_no_jumps {e : X.S → ℝ} (he : IsLocallyConstant e)
    (h : ∀ N : GluedPair c, e (pairPt N).1 = e (partner (pairPt N)).1) (hr : 𝒟.RelAt c x p q) :
    e p = e q := by
  have e1 := he.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) x)
    (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.1)
  have e2 := he.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (partner x))
    (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.2.1)
  rw [← e1, ← e2]
  obtain ⟨N, rfl | rfl⟩ := exists_pairPt hr.1
  · exact h N
  · rw [partner_partner]; exact (h N).symm

lemma apply_rep_proj {e : X.S → ℝ} (he : IsLocallyConstant e)
    (h : ∀ N : GluedPair c, e (pairPt N).1 = e (partner (pairPt N)).1) (hp : p ∈ 𝒟.dom c) :
    e ((𝒟.plumb c).rep (𝒟.proj c p)) = e p := by
  rcases (proj_eq_iff hp (GluingRel.rep_mem (G := 𝒟.plumb c) _)).1
    (GluingRel.proj_rep (G := 𝒟.plumb c) (𝒟.proj c p)).symm with h1 | ⟨x, h1⟩
  · rw [← h1]
  · exact (eq_of_no_jumps he h h1).symm

lemma no_jumps_of_mem_ker {e : locallyConstantFunctions X.S} (h : e ∈ LinearMap.ker (jumpsOf c))
    (N : GluedPair c) : e.1 (pairPt N).1 = e.1 (partner (pairPt N)).1 :=
  sub_eq_zero.1 (congrFun h N)

variable (𝒟 c) in
/-- The locally constant functions on `S` without jumps, as functions on `S_a`. -/
def descendConstants :
    LinearMap.ker (jumpsOf c) →ₗ[ℝ] locallyConstantFunctions (𝒟.gluedSurf c).S where
  toFun e := ⟨fun ζ => e.1.1 ((𝒟.plumb c).rep ζ), (IsLocallyConstant.iff_eventually_eq _).2 fun ζ => by
    obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
    refine (GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).2 ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).1 e.1.2 p, isOpen_dom.mem_nhds hp]
      with q h1 hq
    exact (apply_rep_proj e.1.2 (no_jumps_of_mem_ker e.2) hq).trans
      (h1.trans (apply_rep_proj e.1.2 (no_jumps_of_mem_ker e.2) hp).symm)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma descendConstants_bijective : Bijective (𝒟.descendConstants c) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun e h => ?_
    have h1 : ∀ p ∈ 𝒟.dom c, e.1.1 p = 0 := fun p hp => by
      rw [← apply_rep_proj (𝒟 := 𝒟) e.1.2 (no_jumps_of_mem_ker e.2) hp]
      exact congrFun (congrArg Subtype.val h) (𝒟.proj c p)
    refine Subtype.ext (Subtype.ext (funext fun p => ?_))
    change e.1.1 p = 0
    by_cases hp : p ∈ 𝒟.dom c
    · exact h1 p hp
    · have hp' : ∃ x, c.at' x ≠ 0 ∧ p ∈ 𝒟.disk x 1 := by
        by_contra H
        push Not at H
        exact hp (mem_dom_of_notMem_disk H)
      obtain ⟨x, h0, hx⟩ := hp'
      obtain ⟨q, q', hr⟩ := exists_relAt (𝒟 := 𝒟) h0
      rw [IsLocallyConstant.apply_eq_of_isPreconnected e.1.2 (isPreconnected_cdisk (𝒟 := 𝒟) x)
        (disk_subset_cdisk _ _ hx) (disk_subset_cdisk _ _ hr.2.1)]
      exact h1 q hr.mem_dom
  · rintro ⟨E, hE⟩
    obtain ⟨u, hu, hue⟩ := exists_extension (𝒟 := 𝒟) (c := c) (h := fun _ _ => 0)
      (fun _ => Eventually.of_forall fun _ => Eventually.of_forall fun _ => rfl)
      (g := fun p => E (𝒟.proj c p)) fun p hp => by
        filter_upwards [(GluingRel.eventually_nhds_proj (G := 𝒟.plumb c) hp).1
          ((IsLocallyConstant.iff_eventually_eq _).1 hE _)] with q h1
        rw [h1]
    have huc : IsLocallyConstant u := (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      filter_upwards [hue p] with q h1; linarith
    have hj : (⟨u, huc⟩ : locallyConstantFunctions X.S) ∈ LinearMap.ker (jumpsOf c) := by
      refine funext fun N => sub_eq_zero.2 ?_
      obtain ⟨p, q, hr⟩ := exists_relAt (𝒟 := 𝒟) (pairPt_ne_zero N)
      have e1 := huc.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (pairPt N))
        (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.1)
      have e2 := huc.apply_eq_of_isPreconnected (isPreconnected_cdisk (𝒟 := 𝒟) (partner (pairPt N)))
        (self_mem_cdisk _ zero_le_one) (disk_subset_cdisk _ _ hr.2.2.1)
      change u _ = u _
      rw [e1, e2, hu p hr.mem_dom, hu q hr.symm.mem_dom, hr.proj_eq]
    refine ⟨⟨⟨u, huc⟩, hj⟩, Subtype.ext (funext fun ζ => ?_)⟩
    change u ((𝒟.plumb c).rep ζ) = E ζ
    rw [hu _ (GluingRel.rep_mem (G := 𝒟.plumb c) ζ)]
    exact congrArg E (GluingRel.proj_rep (G := 𝒟.plumb c) ζ)

/-- **`dim I + b₀(S) = n + b₀(S_a)`.** -/
theorem finrank_jumpClasses :
    finrank ℝ (LinearMap.range (𝒟.jumpMap c)) + Nat.card (ConnectedComponents X.S) =
      Nat.card (GluedPair c) + Nat.card (ConnectedComponents (𝒟.gluedSurf c).S) := by
  classical
  have : Fintype (GluedPair c) := Fintype.ofFinite _
  have h1 := (𝒟.jumpMap c).finrank_range_add_finrank_ker
  have h2 := (jumpsOf c).finrank_range_add_finrank_ker
  rw [ker_jumpMap, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at h1
  rw [finrank_locallyConstant,
    (LinearEquiv.ofBijective _ (descendConstants_bijective (𝒟 := 𝒟) (c := c))).finrank_eq,
    finrank_locallyConstant] at h2
  omega

/-- The number of the nodal pairs of `S_a`. -/
lemma ncard_gluedNodes : (𝒟.gluedNodes c).ncard + Nat.card (GluedPair c) = X.nodes.ncard := by
  classical
  have h1 : Nat.card {N : X.nodes // c.1 N = 0} = (𝒟.gluedNodes c).ncard := by
    rw [← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.ofBijective (fun N => ⟨Sym2.map (𝒟.proj c) N.1.1, ?_⟩) ⟨?_, ?_⟩)
    · obtain ⟨x, hx⟩ := exists_nodeOf N.1
      refine ⟨x, by rw [PlumbingPar.at', hx]; exact N.2, ?_⟩
      rw [← hx, nodeOf_eq, Sym2.map_mk]
    · rintro ⟨N, hN⟩ ⟨M, hM⟩ h
      obtain ⟨x, rfl⟩ := exists_nodeOf N
      obtain ⟨y, rfl⟩ := exists_nodeOf M
      have h2 : Sym2.map (𝒟.proj c) (nodeOf x).1 = Sym2.map (𝒟.proj c) (nodeOf y).1 :=
        congrArg Subtype.val h
      rw [nodeOf_eq, nodeOf_eq, Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h2
      have hM' : c.at' (partner y) = 0 := by rw [c.at_partner]; exact hM
      refine Subtype.ext (nodeOf_eq_iff.2 ?_)
      rcases h2 with ⟨h3, -⟩ | ⟨h3, -⟩
      · exact Or.inl (Subtype.ext ((proj_nodal_eq_iff hN ((nodal_mem_dom_iff y).2 hM)).1 h3)).symm
      · right
        rw [Subtype.ext ((proj_nodal_eq_iff hN ((nodal_mem_dom_iff _).2 hM')).1 h3), partner_partner]
    · rintro ⟨e, x, h0, rfl⟩
      refine ⟨⟨nodeOf x, h0⟩, Subtype.ext ?_⟩
      change Sym2.map (𝒟.proj c) (nodeOf x).1 = _
      rw [nodeOf_eq, Sym2.map_mk]
  have : Fintype X.nodes := Fintype.ofFinite _
  rw [← h1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card]
  have h2 := Fintype.card_subtype_compl fun N : X.nodes => c.1 N = 0
  have h3 := Fintype.card_subtype_le fun N : X.nodes => c.1 N = 0
  have h4 : Fintype.card (GluedPair c) = Fintype.card {N : X.nodes // ¬ c.1 N = 0} :=
    Fintype.card_congr (Equiv.refl _)
  omega

/-- **The arithmetic genus of a glued surface**: `g_a(S_a) = g_a(S)`, for every noded surface, every
small disk structure, all gluing constants `|c_x| < 1` and all complex structures which agree with
that of `S` on the discs. -/
theorem arithGenus_gluedC (𝒟 : SmallDiskStructure X) (c : PlumbingPar X)
    (k : AlmostComplexStructure E2 X.S) (hk : 𝒟.AgreesOn k) :
    (𝒟.glueC c k hk).arithGenus = X.arithGenus := by
  change (𝒟.gluedSurf c).arithGenus = X.arithGenus
  have h1 := two_mul_arithGenus (𝒟.gluedSurf c)
  have h2 := two_mul_arithGenus X
  have h3 := finrank_firstCohomology_glued (𝒟 := 𝒟) (c := c)
  have h4 := finrank_jumpClasses (𝒟 := 𝒟) (c := c)
  have h5 := ncard_gluedNodes (𝒟 := 𝒟) (c := c)
  have h6 : (𝒟.gluedSurf c).nodes = 𝒟.gluedNodes c := rfl
  rw [h6] at h1
  omega

end SmallDiskStructure

end GWMemoir.General

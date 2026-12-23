import GWMemoir.P1WId11

/-!
# Forms on a surface with components `S²` and their block representatives

HWZ, *Applications of Polyfold Theory I*, Memoirs AMS 248, no. 1179, §1.2 (p. 7) and §3.1
(pp. 66–67).

* `P1WiBase u`: a continuous map of class `3` off the nodal points, with polar expressions at the
  nodal points which differ from their limits by elements of `H³`;
* **`P1WiOn u δ ξ`**: the `(0,1)`-forms along `u` of class `(2, δ)`: anti-linear, of class
  `H²_loc` and continuous off the nodal points, with polar expressions of class `H^{2,δ}`;
* **`p1wi_on_of_rep`**: a form with block representatives agrees almost everywhere with a form of
  this class;
* **`p1wi_rep_of_on`**: every form of this class has block representatives.
-/

set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric MeasureTheory
open Polyfold Polyfold.CylinderSobolev

noncomputable section

namespace GWMemoir

open AreaR

/-- The transition function `β`. -/
local notation "β" => Real.smoothTransition

/-! ## 1. Almost everywhere -/

/-- A property which is `1`-periodic in `t` and holds almost everywhere on the cylinder holds
almost everywhere in the plane. -/
lemma p1wi_ae_per {q : ℝ × ℝ → Prop} (hq : ∀ s t, q (s, t + 1) ↔ q (s, t)) (h : ∀ᵐ x ∂cyl, q x) :
    ∀ᵐ x : ℝ × ℝ, q x := by
  have hn : ∀ (n : ℤ) s t, q (s, t + n) ↔ q (s, t) := fun n => by
    induction n using Int.induction_on with
    | zero => intro s t; simp
    | succ n ih =>
      intro s t
      have := hq s (t + n)
      push_cast at ih ⊢
      rw [← ih s t, ← this, add_assoc]
    | pred n ih =>
      intro s t
      have := hq s (t + (-n - 1 : ℤ))
      push_cast at ih this ⊢
      rw [← ih s t, ← this]
      ring_nf
  rw [cyl_eq_vol_restrict, ae_restrict_iff' (MeasurableSet.univ.prod measurableSet_Ioc)] at h
  have h1 : ∀ n : ℤ, ∀ᵐ x : ℝ × ℝ, x + (0, (n : ℝ)) ∈ (univ : Set ℝ) ×ˢ Ioc (0 : ℝ) 1 →
      q (x + (0, (n : ℝ))) := fun n =>
    (measurePreserving_add_right (volume : Measure (ℝ × ℝ))
      (0, (n : ℝ))).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.2 h1] with x hx
  have h2 := hx (-(⌈x.2⌉ - 1))
  have h3 : x + (0, ((-(⌈x.2⌉ - 1) : ℤ) : ℝ)) = (x.1, x.2 + ((-(⌈x.2⌉ - 1) : ℤ) : ℝ)) := by
    ext <;> simp
  rw [h3] at h2
  refine (hn _ _ _).1 (h2 ⟨mem_univ _, ?_, ?_⟩)
  · push_cast; linarith [Int.ceil_lt_add_one x.2]
  · push_cast; linarith [Int.le_ceil x.2]

/-- A property which holds almost everywhere near every point of `O`. -/
lemma p1wi_ae_of_local {O : Set (ℝ × ℝ)} {q : ℝ × ℝ → Prop}
    (h : ∀ p ∈ O, ∀ᶠ x in 𝓝 p ⊓ ae volume, q x) : ∀ᵐ x : ℝ × ℝ, x ∈ O → q x := by
  have h1 : volume {x : ℝ × ℝ | x ∈ O ∧ ¬ q x} = 0 := by
    refine measure_null_of_locally_null _ fun p hp => ?_
    obtain ⟨U, hU, t, ht, hUt⟩ := Filter.eventually_inf.1 (h p hp.1)
    refine ⟨U ∩ {x | x ∈ O ∧ ¬ q x}, inter_mem (mem_nhdsWithin_of_mem_nhds hU)
      self_mem_nhdsWithin, ?_⟩
    exact measure_mono_null (fun x hx hxt => hx.2.2 (hUt x ⟨hx.1, hxt⟩))
      (show volume tᶜ = 0 from ht)
  refine measure_mono_null (fun x hx => ?_) h1
  exact Classical.not_imp.1 hx

/-! ## 2. The classes -/

section Cls

variable {m : ℕ} {X : NodalSurface m} {ι : Type} (c : ι → S2 → X.S)

/-- **A map of class `3` off the nodal points, with limits of class `H³` at the nodal points.** -/
structure P1WiBase (u : X.S → S2) : Prop where
  cont : Continuous u
  reg : ∀ w z, c w z ∉ X.nodalPts → P1WiU (u ∘ c w) z
  node : ∀ w z, c w z ∈ X.nodalPts → ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source →
    ψ z = 0 → P1WiMu (fun p => (u (c w (p1wiSg ψ p)) : E3)) (u (c w z))

/-- **The `(0,1)`-forms along `u` of class `(2, δ)`.** -/
structure P1WiOn (u : X.S → S2) (δ : ℝ) (ξ : Form E2 X) : Prop where
  anti : ∀ w z, c w z ∉ X.nodalPts →
    (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z))
  reg : ∀ w z, c w z ∉ X.nodalPts →
    P1WiF (u ∘ c w) (fun y => ξ (c w y)) z ∧ ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z
  node : ∀ w z, c w z ∈ X.nodalPts → ∀ ψ : OpenPartialHomeomorph S2 ℂ, P1WiHol ψ → z ∈ ψ.source →
    ψ z = 0 → P1WiEnd 2 δ (p1wiRd ψ (u ∘ c w) fun y => ξ (c w y))

/-- **The atlas keeps away from the nodal points.** -/
structure P1WiAtl {u : X.S → S2} (A : SectionAtlas (E := E2) X u) : Prop where
  src : ∀ i, ∀ p ∈ sobInv_K, u (X.discPt (A.center i) (A.ε i) p) ∈
    (extChartAt 𝓘(ℝ, E2) (u (A.center i))).source
  disc : ∀ i, ∀ p ∈ sobInv_K, X.discPt (A.center i) (A.ε i) p ∉ X.nodalPts
  pol : ∀ j (p : ℝ × ℝ), A.s0 j ≤ p.1 → X.polar (A.hol j) p ∉ X.nodalPts

variable {c} {u : X.S → S2} {δ : ℝ} {ξ ζ : Form E2 X}

theorem P1WiOn.add (h : P1WiOn c u δ ξ) (h' : P1WiOn c u δ ζ) : P1WiOn c u δ (ξ + ζ) where
  anti w z hz := by
    have h1 := h.anti w z hz
    have h2 := h'.anti w z hz
    rw [Pi.add_apply, ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, h1, h2, neg_add]
  reg w z hz := by
    obtain ⟨h1, h2⟩ := h.reg w z hz
    obtain ⟨h3, h4⟩ := h'.reg w z hz
    have e : p1wiHF (u ∘ c w) (fun y => (ξ + ζ) (c w y)) = fun x =>
        p1wiHF (u ∘ c w) (fun y => ξ (c w y)) x + p1wiHF (u ∘ c w) (fun y => ζ (c w y)) x :=
      funext fun x => p1wiHat_add _ _ _ _
    refine ⟨?_, by rw [e]; exact h2.add h4⟩
    change SobInvHloc 2 (p1wiHF (u ∘ c w) (fun y => (ξ + ζ) (c w y))) z
    rw [e]
    exact SobInvAt.add h1 h3
  node w z hz ψ hψ hs h0 := by
    refine ((h.node w z hz ψ hψ hs h0).add (h'.node w z hz ψ hψ hs h0)).congr (s₁ := 0)
      fun p _ => ?_
    rw [p1wiRd, p1wiRd, p1wiRd, ← add_apply]
    exact congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wiHat_add _ _ _ _).symm

theorem P1WiOn.smul (r : ℝ) (h : P1WiOn c u δ ξ) : P1WiOn c u δ (r • ξ) where
  anti w z hz := by
    rw [Pi.smul_apply, ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, h.anti w z hz,
      smul_neg]
  reg w z hz := by
    obtain ⟨h1, h2⟩ := h.reg w z hz
    have e : p1wiHF (u ∘ c w) (fun y => (r • ξ) (c w y)) = fun x =>
        (r • ContinuousLinearMap.id ℝ (E3 →L[ℝ] E3)) (p1wiHF (u ∘ c w) (fun y => ξ (c w y)) x) :=
      funext fun x => p1wiHat_smul _ _ _ _
    refine ⟨?_, by rw [e]; exact (ContinuousLinearMap.continuous _).continuousAt.comp h2⟩
    change SobInvHloc 2 (p1wiHF (u ∘ c w) (fun y => (r • ξ) (c w y))) z
    rw [e]
    exact gwIsoIR_sobInvAt_clm h1 _
  node w z hz ψ hψ hs h0 := by
    refine ((h.node w z hz ψ hψ hs h0).clm (r • ContinuousLinearMap.id ℝ E3)).congr (s₁ := 0)
      fun p _ => ?_
    rw [p1wiRd, p1wiRd]
    exact congrArg (fun T : E3 →L[ℝ] E3 => T (p1wiVe ψ p)) (p1wiHat_smul _ _ r _).symm

end Cls

/-! ## 3. The component of a nodal point -/

section Comp

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)

include hC in
lemma p1wi_range_clopen (w : ι) : IsClopen (range (c w)) := by
  refine ⟨⟨?_⟩, (hC.cmp w).oe.isOpen_range⟩
  have h : (range (c w))ᶜ = ⋃ w' ∈ {w' | w' ≠ w}, range (c w') := by
    ext x
    simp only [mem_compl_iff, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · intro hx
      obtain ⟨w', z, hz⟩ := hC.surj x
      exact ⟨w', fun h => hx ⟨z, h ▸ hz⟩, z, hz⟩
    · rintro ⟨w', hw', z, rfl⟩ ⟨z', hz'⟩
      exact hw' (hC.inj hz').1.symm
  rw [h]
  exact isOpen_biUnion fun w' _ => (hC.cmp w').oe.isOpen_range

include hC in
/-- **The polar coordinates at a nodal point stay in its component.** -/
theorem p1wi_polar_range {w : ι} {z : S2} {φ : OpenPartialHomeomorph X.S ℂ}
    (hφ : X.IsHolChart φ (c w z)) {s₀ : ℝ} (hs : ∀ p : ℝ × ℝ, s₀ ≤ p.1 → expPolar p ∈ φ.target)
    {p : ℝ × ℝ} (hp : s₀ ≤ p.1) : expPolar p ∈ (p1wiCc (hC.cmp w) φ).target := by
  rw [p1wiCc_target]
  refine ⟨hs p hp, ?_⟩
  set K : Set (ℝ × ℝ) := {p | s₀ ≤ p.1} with hK
  have hKc : IsPreconnected K := by
    have : K = Ici s₀ ×ˢ univ := by ext q; simp [hK]
    rw [this]; exact isPreconnected_Ici.prod isPreconnected_univ
  have h1 := hKc.image _ (X.continuousOn_polar hs)
  have h0 : (0 : ℂ) ∈ φ.target := by rw [← hφ.2.1]; exact φ.map_source hφ.1
  have h2 : φ.symm 0 = c w z := by rw [← hφ.2.1]; exact φ.left_inv hφ.1
  have h3 : ∀ᶠ ζ in 𝓝 (0 : ℂ), φ.symm ζ ∈ range (c w) := by
    refine (φ.continuousAt_symm h0).preimage_mem_nhds
      ((hC.cmp w).oe.isOpen_range.mem_nhds ?_)
    rw [h2]; exact mem_range_self z
  obtain ⟨s₁, hs₁⟩ := areaR_exists_s_mem h3
  have h4 : (X.polar φ '' K ∩ range (c w)).Nonempty :=
    ⟨X.polar φ (max s₀ s₁, 0), mem_image_of_mem _ (show s₀ ≤ max s₀ s₁ from le_max_left _ _),
      hs₁ _ (le_max_right _ _)⟩
  exact h1.subset_isClopen (p1wi_range_clopen hC w) h4 (mem_image_of_mem _ hp)

end Comp

/-! ## 4. Necks -/

section Neck

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

/-- The chart of the neck `j` as a chart of the component `w`. -/
abbrev p1wiPs (A : SectionAtlas (E := E2) X u) (j : Fin A.nn) (w : ι) :
    OpenPartialHomeomorph S2 ℂ := p1wiCc (hC.cmp w) (A.hol j)

include hJ in
/-- **The chart of a neck.** -/
theorem p1wi_neck_data {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) :
    P1WiHol (p1wiPs hC A j w) ∧ z ∈ (p1wiPs hC A j w).source ∧ p1wiPs hC A j w z = 0 ∧
      ∀ p : ℝ × ℝ, A.s0 j ≤ p.1 → expPolar p ∈ (p1wiPs hC A j w).target ∧
        c w (p1wiSg (p1wiPs hC A j w) p) = X.polar (A.hol j) p ∧
        u (c w (p1wiSg (p1wiPs hC A j w) p)) ∈ (extChartAt 𝓘(ℝ, E2) (u (c w z))).source := by
  have h1 := A.isHol j
  rw [← hz] at h1
  refine ⟨p1wi_hol_ch _ (hJ w) (p1wi_holChart h1), (p1wiCc_source _ _).2 h1.1, h1.2.1,
    fun p hp => ?_⟩
  have h2 := p1wi_polar_range hC h1 (fun p hp => (A.neck_chart j p hp).1) hp
  have h3 : c w (p1wiSg (p1wiPs hC A j w) p) = X.polar (A.hol j) p := p1wiCc_symm _ h2
  refine ⟨h2, h3, ?_⟩
  rw [h3, hz]
  exact (A.neck_chart j p hp).2

/-- A class of maps of `S²` read in polar coordinates. -/
lemma p1wi_sg_class {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}
    {ψ : OpenPartialHomeomorph S2 ℂ} (hψ : P1WiHol ψ) {p : ℝ × ℝ} (hp : expPolar p ∈ ψ.target)
    {f : S2 → E} (hf : SobInvHloc k f (p1wiSg ψ p)) :
    SobInvAt saGL k (fun q => f (p1wiSg ψ q)) p := by
  obtain ⟨ρ, P⟩ := p1wi_par_sg hψ hp
  exact p1wi_fun_change (L := sobInv_LE2) (L' := saGL) (p1wi_par_chart _ _) P
    (extChartAt_to_inv _) hf

/-- The chart of the target, in `ℝ³`, along a map of class `3`. -/
lemma p1wi_T2_class {a : ℝ × ℝ → S2} {p : ℝ × ℝ} (ha : SobInvAt saGL 3 (fun q => (a q : E3)) p)
    {b : S2} (hab : a p ∈ (extChartAt 𝓘(ℝ, E2) b).source) :
    SobInvAt saGL 3 (fun q => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (a q))) p :=
  (p1wi_comp ha (T := fun e => p1wiT2 b (extChartAt 𝓘(ℝ, E2) b (retr e)))
    ((p1wi_chart_retr hab).mono fun e he => (contDiff_p1wiT2 b).contDiffAt.comp e he)).congr
    (Eventually.of_forall fun q => by simp only [retr_coe])

/-- The vector given by the neck blocks. -/
def p1wiPh (v : (fibreBlocks A δ h0 hmono) 0) (j : Fin A.nn) (q : ℝ × ℝ) : E2 :=
  ∑ k, ((β (q.1 - A.s0 j))⁻¹ * gwIsoQ_repH (fNeckBlock v j k) q) • Module.finBasis ℝ E2 k

/-- The reading in `ℝ³` given by the neck blocks. -/
def p1wiRr (v : (fibreBlocks A δ h0 hmono) 0) (j : Fin A.nn) (w : ι) (q : ℝ × ℝ) : E3 :=
  p1wiT2 (u (A.node j)) (extChartAt 𝓘(ℝ, E2) (u (A.node j))
    (u (c w (p1wiSg (p1wiPs hC A j w) q)))) (p1wiPh v j q)

lemma p1wi_sg_per (ψ : OpenPartialHomeomorph S2 ℂ) (s t : ℝ) :
    p1wiSg ψ (s, t + 1) = p1wiSg ψ (s, t) ∧ p1wiVe ψ (s, t + 1) = p1wiVe ψ (s, t) := by
  simp only [p1wiSg, p1wiVe, expPolar_add_one, and_self]

lemma p1wi_rd_per' (ψ : OpenPartialHomeomorph S2 ℂ) (u : S2 → S2) (ξ : S2 → E2 →L[ℝ] E2) (s t : ℝ) :
    p1wiRd ψ u ξ (s, t + 1) = p1wiRd ψ u ξ (s, t) := by
  rw [p1wiRd, p1wiRd, (p1wi_sg_per ψ s t).1, (p1wi_sg_per ψ s t).2]

lemma p1wi_ph_per (v : (fibreBlocks A δ h0 hmono) 0) (j : Fin A.nn) (s t : ℝ) :
    p1wiPh v j (s, t + 1) = p1wiPh v j (s, t) := by
  simp only [p1wiPh, gwIsoQ_repH_per]

lemma p1wi_rr_per (v : (fibreBlocks A δ h0 hmono) 0) (j : Fin A.nn) (w : ι) (s t : ℝ) :
    p1wiRr hC v j w (s, t + 1) = p1wiRr hC v j w (s, t) := by
  rw [p1wiRr, p1wiRr, p1wi_ph_per, (p1wi_sg_per _ s t).1]

include hJ in
/-- **The reading of a form with representative `v`.** -/
theorem p1wi_neck_ae {v : (fibreBlocks A δ h0 hmono) 0} {ξ : Form E2 X} (h : IsFormRep ξ v)
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) :
    ∀ᵐ q : ℝ × ℝ, A.s0 j < q.1 →
      p1wiRd (p1wiPs hC A j w) (u ∘ c w) (fun y => ξ (c w y)) q = p1wiRr hC v j w q := by
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  refine p1wi_ae_per (fun s t => by rw [p1wi_rd_per', p1wi_rr_per]) ?_
  have h1 : ∀ᵐ q ∂cyl, ∀ k : Fin (Module.finrank ℝ E2),
      formNeckRep A j k ξ q = gwIsoQ_repH (fNeckBlock v j k) q := ae_all_iff.2 fun k =>
    (h.2 j k).symm.trans (gwIsoQ_repH_ae _)
  filter_upwards [h1] with q hq hqs
  obtain ⟨h2, h3, h4⟩ := hd q hqs.le
  have hβ : β (q.1 - A.s0 j) ≠ 0 := (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  have h5 : X.formInPolar u ξ (A.hol j) (A.node j) q = p1wiPh v j q := by
    rw [← (Module.finBasis ℝ E2).sum_repr (X.formInPolar u ξ (A.hol j) (A.node j) q), p1wiPh]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hq k, formNeckRep, ← mul_assoc, inv_mul_cancel₀ hβ, one_mul]
    rfl
  rw [hz] at h4
  rw [p1wi_polar_T2 (hC.cmp w) hψ (A.node j) h2 h4, h5]
  rfl

include hJ in
/-- The regularity of the reading. -/
theorem p1wi_neck_cls (hB : P1WiBase c u) (hA : P1WiAtl A) (v : (fibreBlocks A δ h0 hmono) 0)
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) {p : ℝ × ℝ} (hp : A.s0 j < p.1) :
    SobInvAt saGL 2 (p1wiRr hC v j w) p := by
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  obtain ⟨h2, h3, h4⟩ := hd p hp.le
  have hn : c w (p1wiSg (p1wiPs hC A j w) p) ∉ X.nodalPts := by rw [h3]; exact hA.pol j p hp.le
  rw [hz] at h4
  have h5 := p1wi_T2_class (a := fun q => u (c w (p1wiSg (p1wiPs hC A j w) q)))
    (p1wi_sg_class (f := fun y => (u (c w y) : E3)) hψ h2 (hB.reg w _ hn)) h4
  have h6 : SobInvAt saGL 2 (p1wiPh v j) p := by
    refine p1wi_sum _ fun k _ => gwIsoCmpA_sobInvAt_vec ?_ _
    refine p1wi_mul (p1wi_smooth ?_) (gwIsoCmpA_repH_sobInvAt _ p)
    filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with q hq
    have hq : A.s0 j < q.1 := hq
    exact ((Real.smoothTransition.contDiff.comp (contDiff_fst.sub contDiff_const)).contDiffAt).inv
      (Real.smoothTransition.pos_of_pos (by linarith)).ne'
  exact p1wi_bilin (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3)) h5 h6

include hJ in
/-- **Near the points of a neck** a form with a representative agrees almost everywhere with a
continuous form of class `2`. -/
theorem p1wi_neck_ess (hB : P1WiBase c u) (hA : P1WiAtl A) {v : (fibreBlocks A δ h0 hmono) 0}
    {ξ : Form E2 X} (h : IsFormRep ξ v) (ha : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)))
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) {p : ℝ × ℝ} (hp : A.s0 j < p.1) :
    P1WiEss 2 (p1wiHF (u ∘ c w) fun y => ξ (c w y)) (p1wiSg (p1wiPs hC A j w) p) := by
  obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
  obtain ⟨ρ, P⟩ := p1wi_par_sg hψ (hd p hp.le).1
  set ψ := p1wiPs hC A j w with hψd
  have hn : ∀ q : ℝ × ℝ, A.s0 j < q.1 → c w (p1wiSg ψ q) ∉ X.nodalPts := fun q hq => by
    rw [(hd q hq.le).2.1]; exact hA.pol j q hq.le
  have hcl : ∀ q : ℝ × ℝ, A.s0 j < q.1 → SobInvAt saGL 2 (fun q => p1wiAx (p1wiVe ψ q)
      (p1wiSg ψ q) (u (c w (p1wiSg ψ q))) (p1wiRr hC v j w q)) q := fun q hq => by
    obtain ⟨h2, h3, h4⟩ := hd q hq.le
    exact p1wi_ax_class (y := p1wiSg ψ) (q := fun q => u (c w (p1wiSg ψ q))) (p1wi_ve_ne hψ h2)
      (p1wi_sg_smooth hψ h2).2 (p1wi_sg_smooth hψ h2).1
      (p1wi_sg_class hψ h2 (hB.reg w _ (hn q hq))) (p1wi_neck_cls hC hJ hB hA v hz hq)
  have hev : ∀ᶠ q in 𝓝 p, A.s0 j < q.1 :=
    continuous_fst.continuousAt.eventually (lt_mem_nhds hp)
  refine p1wi_ess_of_par P (hcl p hp) (hev.mono fun q hq => (hcl q hq).1) ?_
  filter_upwards [mem_inf_of_left hev, mem_inf_of_right (p1wi_neck_ae hC hJ h hz)] with q hq hq'
  rw [p1wi_hat_of_rd' hψ (hd q (le_of_lt hq)).1 (ha w _ (hn q hq)), hq' hq]
  rfl

include hJ in
/-- **The reading of the neck blocks is of class `(2, δ₀)`.** -/
theorem p1wi_neck_end (hB : P1WiBase c u) (v : (fibreBlocks A δ h0 hmono) 0)
    {j : Fin A.nn} {w : ι} {z : S2} (hz : c w z = A.node j) :
    P1WiEnd 2 (δ 0) (p1wiRr hC v j w) := by
  obtain ⟨hψ, hzs, hz0, hd⟩ := p1wi_neck_data hC hJ hz
  have hnod : c w z ∈ X.nodalPts := by rw [hz]; exact A.node_nodal j
  have h1 := hB.node w z hnod _ hψ hzs hz0
  have h2 : ∀ᶠ e in 𝓝 (u (c w z) : E3), ContDiffAt ℝ ∞ (fun e =>
      p1wiT2 (u (c w z)) (extChartAt 𝓘(ℝ, E2) (u (c w z)) (retr e))) e :=
    (p1wi_chart_retr (mem_extChartAt_source _)).mono fun e he =>
      (contDiff_p1wiT2 _).contDiffAt.comp e he
  have h3 := h1.comp h2
  have h4 : P1WiEnd 2 (δ 0) (p1wiPh v j) := by
    refine ⟨A.s0 j + 1, fun p hp => ?_, fun s t _ => p1wi_ph_per v j s t, fun s hs ℓ => ?_⟩
    · refine tendsto_finsetSum _ fun k _ => ?_
      refine Tendsto.smul_const (Tendsto.mul ?_ (gwIsoQ_repH_continuous _).continuousAt) _
      refine ContinuousAt.inv₀ (by fun_prop) ?_
      exact (Real.smoothTransition.pos_of_pos (by linarith)).ne'
    · have hδ := Neck.δ_nonneg δ h0 hmono 0
      refine (P1WiH.sum Finset.univ hδ fun k _ => (P1WiH.cut (P1WiH.congr
        ⟨hδ, fNeckBlock v j k, gwIsoQ_repH_ae _⟩ EventuallyEq.rfl) s).smul
          (ℓ (Module.finBasis ℝ E2 k))).congr' fun p => ?_
      rw [p1wiPh, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases hps : p.1 ≤ s
      · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]; ring
      · push Not at hps
        rw [Real.smoothTransition.one_of_one_le (show 1 ≤ p.1 - A.s0 j by linarith)]; ring
  refine (h3.bilin h4 (ContinuousLinearMap.id ℝ (E2 →L[ℝ] E3))).congr (s₁ := 0) fun p _ => ?_
  rw [p1wiRr, ← hz]
  simp only [retr_coe]
  rfl

end Neck

/-! ## 5. From the blocks to the form -/

section Main

variable {m : ℕ} {X : NodalSurface m} {ι : Type} {c : ι → S2 → X.S} (hC : P1WiComps c)
  (hJ : ∀ w z, X.j.J (c w z) = jStdMap z) {u : X.S → S2} {A : SectionAtlas (E := E2) X u}
  {δ : ℕ → ℝ} {h0 : 0 ≤ δ 0} {hmono : StrictMono δ}

lemma p1wi_disc_sub {p : ℝ × ℝ} (hp : p ∈ discD) : p ∈ sobInv_K := by
  have h : p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 := hp
  exact h.le

open Classical in
variable (c u) in
/-- The form of the essential limits, `0` at the nodal points. -/
def p1wiFx (ζ : Form E2 X) : Form E2 X := fun x =>
  if x ∈ X.nodalPts then 0 else if h : ∃ a : ι × S2, c a.1 a.2 = x then
    p1wiFr (u ∘ c h.choose.1) (fun y => ζ (c h.choose.1 y)) h.choose.2 else 0

lemma p1wi_fx_nodal {ζ : Form E2 X} {x : X.S} (hx : x ∈ X.nodalPts) : p1wiFx c u ζ x = 0 :=
  if_pos hx

include hC in
lemma p1wi_fx_eq {ζ : Form E2 X} {w : ι} {z : S2} (hz : c w z ∉ X.nodalPts) :
    p1wiFx c u ζ (c w z) = p1wiFr (u ∘ c w) (fun y => ζ (c w y)) z := by
  have h : ∃ a : ι × S2, c a.1 a.2 = c w z := ⟨(w, z), rfl⟩
  rw [p1wiFx, if_neg hz, dif_pos h]
  obtain ⟨h1, h2⟩ := hC.inj h.choose_spec
  rw [h2]
  have : ∀ w', w' = w → p1wiFr (u ∘ c w') (fun y => ζ (c w' y)) z =
      p1wiFr (u ∘ c w) (fun y => ζ (c w y)) z := fun w' e => by rw [e]
  exact this _ h1

include hC in
/-- Near a point which is not nodal there are no nodal points. -/
lemma p1wi_near {w : ι} {z : S2} (hz : c w z ∉ X.nodalPts) :
    ∀ᶠ y in 𝓝 z, c w y ∉ X.nodalPts :=
  (hC.cmp w).oe.continuous.continuousAt.preimage_mem_nhds
    (X.finite_nodalPts.isClosed.isOpen_compl.mem_nhds hz)

include hC in
/-- Near a nodal point there are no other nodal points. -/
lemma p1wi_near_nodal (w : ι) (z : S2) : ∀ᶠ y in 𝓝[≠] z, c w y ∉ X.nodalPts := by
  have h1 : (X.nodalPts \ {c w z}).Finite := X.finite_nodalPts.subset sdiff_subset
  have h2 : ∀ᶠ y in 𝓝 z, c w y ∉ X.nodalPts \ {c w z} :=
    (hC.cmp w).oe.continuous.continuousAt.preimage_mem_nhds
      (h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h2] with y hy hyz hn
  exact hy ⟨hn, fun h => hyz (hC.inj h).2⟩

include hC in
/-- **The cover of the surface**, on the components. -/
lemma p1wi_cover (A : SectionAtlas (E := E2) X u) {w : ι} {z : S2} (hz : c w z ∉ X.nodalPts) :
    (∃ i, ∃ z₀ : S2, ∃ p ∈ discD, c w z₀ = A.center i ∧ z = p1wiDi z₀ (A.ε i) p) ∨
      ∃ j, ∃ z₀ : S2, ∃ p : ℝ × ℝ, A.s0 j < p.1 ∧ c w z₀ = A.node j ∧
        c w z = X.polar (A.hol j) p := by
  rcases A.cover (c w z) with ⟨i, p, hp, hx⟩ | ⟨j, hx | ⟨p, hp, hx⟩⟩
  · obtain ⟨w', z', hz'⟩ := hC.surj (A.center i)
    rw [← hz', hC.disc] at hx
    obtain ⟨h1, h2⟩ := hC.inj hx
    subst h1
    exact Or.inl ⟨i, z', p, show p.1 ^ 2 + (p.2 - 1 / 2) ^ 2 < 1 / 8 by linarith, hz', h2⟩
  · exact absurd (by rw [hx]; exact A.node_nodal j) hz
  · obtain ⟨w', z', hz'⟩ := hC.surj (A.node j)
    have h1 := A.isHol j
    rw [← hz'] at h1
    have h2 := p1wi_polar_range hC h1 (fun p hp => (A.neck_chart j p hp).1)
      (show A.s0 j ≤ p.1 by linarith)
    have h3 : c w' (p1wiSg (p1wiCc (hC.cmp w') (A.hol j)) p) = X.polar (A.hol j) p :=
      p1wiCc_symm _ h2
    rw [← h3] at hx
    obtain ⟨h4, -⟩ := hC.inj hx
    subst h4
    exact Or.inr ⟨j, z', p, by linarith, hz', by rw [hx, h3]⟩

include hC hJ in
/-- **A form with a representative** agrees near every point which is not nodal almost everywhere
with a continuous form of class `2`. -/
theorem p1wi_ess_of_rep (hB : P1WiBase c u) (hA : P1WiAtl A) {v : (fibreBlocks A δ h0 hmono) 0}
    {ζ : Form E2 X} (h : IsFormRep ζ v) (ha : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ζ (c w z)) = -((ζ (c w z)).comp (jStdMap z)))
    {w : ι} {z : S2} (hz : c w z ∉ X.nodalPts) :
    P1WiEss 2 (p1wiHF (u ∘ c w) fun y => ζ (c w y)) z := by
  rcases p1wi_cover hC A hz with ⟨i, z₀, p, hp, hz₀, rfl⟩ | ⟨j, z₀, p, hp, hz₀, hx⟩
  · exact p1wi_disc_ess hC h hB.cont hz₀ hp (hB.reg w _ hz)
  · obtain ⟨-, -, -, hd⟩ := p1wi_neck_data hC hJ hz₀
    rw [← (hd p hp.le).2.1] at hx
    rw [(hC.inj hx).2]
    exact p1wi_neck_ess hC hJ hB hA h ha hz₀ hp

lemma p1wi_formDisc_congr {ξ ζ : Form E2 X} {i : Fin A.nd} {d k} {q : ℝ × ℝ}
    (h : discCut q ≠ 0 →
      ζ (X.discPt (A.center i) (A.ε i) q) = ξ (X.discPt (A.center i) (A.ε i) q)) :
    formDiscRep A i d k ζ q = formDiscRep A i d k ξ q := by
  by_cases hq : discCut q = 0
  · rw [formDiscRep, formDiscRep, hq, zero_mul, zero_mul]
  · unfold formDiscRep formAt
    rw [h hq]

lemma p1wi_formNeck_congr {ξ ζ : Form E2 X} {j : Fin A.nn} {k} {q : ℝ × ℝ}
    (h : A.s0 j < q.1 → ζ (X.polar (A.hol j) q) = ξ (X.polar (A.hol j) q)) :
    formNeckRep A j k ζ q = formNeckRep A j k ξ q := by
  by_cases hq : q.1 ≤ A.s0 j
  · rw [formNeckRep, formNeckRep, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul,
      zero_mul]
  · unfold formNeckRep NodalSurface.formInPolar
    rw [h (not_le.1 hq)]

/-- A property which holds almost everywhere holds almost everywhere on the cylinder. -/
lemma p1wi_cyl_of {q : ℝ × ℝ → Prop} (h : ∀ᵐ x : ℝ × ℝ, q x) : ∀ᵐ x ∂cyl, q x := by
  rw [cyl_eq_vol_restrict]; exact ae_restrict_of_ae h

include hC hJ in
/-- **From the blocks to the form**: a form which is anti-linear off the nodal points and has
block representatives agrees almost everywhere with a form of class `(2, δ₀)` with the same
representatives. -/
theorem p1wi_on_of_rep (hB : P1WiBase c u) (hA : P1WiAtl A) {v : (fibreBlocks A δ h0 hmono) 0}
    {ζ : Form E2 X} (h : IsFormRep ζ v) (ha : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ζ (c w z)) = -((ζ (c w z)).comp (jStdMap z))) :
    ∃ ξ : Form E2 X, P1WiOn c u (δ 0) ξ ∧ (∀ x ∈ X.nodalPts, ξ x = 0) ∧ IsFormRep ξ v := by
  set ξ := p1wiFx c u ζ with hξ
  have huc : ∀ w, Continuous (u ∘ c w) := fun w => hB.cont.comp (hC.cmp w).oe.continuous
  have hE : ∀ w z, c w z ∉ X.nodalPts → P1WiEss 2 (p1wiHF (u ∘ c w) fun y => ζ (c w y)) z :=
    fun w z hz => p1wi_ess_of_rep hC hJ hB hA h ha hz
  have hF := fun w z (hz : c w z ∉ X.nodalPts) =>
    p1wi_fr (Eventually.of_forall fun x => (huc w).continuousAt) (hB.reg w z hz) (hE w z hz)
  have hloc : ∀ w z, c w z ∉ X.nodalPts → (fun y => p1wiFr (u ∘ c w) (fun y => ζ (c w y)) y)
      =ᶠ[𝓝 z] fun y => ξ (c w y) := fun w z hz =>
    (p1wi_near hC hz).mono fun y hy => (p1wi_fx_eq hC hy).symm
  have hanti : ∀ w z, c w z ∉ X.nodalPts →
      (jStdMap (u (c w z))).comp (ξ (c w z)) = -((ξ (c w z)).comp (jStdMap z)) := by
    intro w z hz
    rw [hξ, p1wi_fx_eq hC hz]
    exact p1wi_fr_anti (huc w).continuousAt (Eventually.of_forall fun x => (huc w).continuousAt)
      (hB.reg w z hz) (hE w z hz) ((p1wi_near hC hz).mono fun y hy => ha w y hy)
  have hreg : ∀ w z, c w z ∉ X.nodalPts → P1WiF (u ∘ c w) (fun y => ξ (c w y)) z ∧
      ContinuousAt (p1wiHF (u ∘ c w) fun y => ξ (c w y)) z := by
    intro w z hz
    obtain ⟨h1, h2, -⟩ := hF w z hz
    have e : p1wiHF (u ∘ c w) (p1wiFr (u ∘ c w) fun y => ζ (c w y)) =ᶠ[𝓝 z]
        p1wiHF (u ∘ c w) fun y => ξ (c w y) := (hloc w z hz).mono fun y hy =>
      congrArg (p1wiHat y (u (c w y))) hy
    exact ⟨p1wi_hloc_congr h1 e, h2.self_of_nhds.congr e⟩
  have hae : ∀ w (τ : ℝ × ℝ → S2) (ρ : S2 → ℝ × ℝ) (v₀ : ℝ × ℝ), P1WiPar τ ρ v₀ →
      c w (τ v₀) ∉ X.nodalPts → ∀ᶠ v in 𝓝 v₀ ⊓ ae volume, ζ (c w (τ v)) = ξ (c w (τ v)) := by
    intro w τ ρ v₀ P hv₀
    have h1 := (hF w _ hv₀).2.2 τ ρ v₀ P rfl
    filter_upwards [h1, mem_inf_of_left (P.cont.eventually (hloc w _ hv₀))] with v h2 h3
    exact h2.trans h3
  have hrep : IsFormRep ξ v := by
    refine ⟨fun i d k => (h.1 i d k).trans ?_, fun j k => (h.2 j k).trans ?_⟩
    · obtain ⟨w, z, hz⟩ := hC.surj (A.center i)
      have h1 : ∀ᵐ q : ℝ × ℝ, q ∈ discD → ζ (X.discPt (A.center i) (A.ε i) q) =
          ξ (X.discPt (A.center i) (A.ε i) q) := by
        refine p1wi_ae_of_local fun p hp => ?_
        simp only [← hz, hC.disc]
        refine hae w _ _ p (p1wi_par_disc z (A.ε_pos i).ne' p) ?_
        rw [← hC.disc, hz]
        exact hA.disc i p (p1wi_disc_sub hp)
      filter_upwards [p1wi_cyl_of h1] with q hq
      exact p1wi_formDisc_congr fun hc => hq (discD_of_discCut_ne hc)
    · obtain ⟨w, z, hz⟩ := hC.surj (A.node j)
      obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz
      have h1 : ∀ᵐ q : ℝ × ℝ, q ∈ {q : ℝ × ℝ | A.s0 j < q.1} → ζ (X.polar (A.hol j) q) =
          ξ (X.polar (A.hol j) q) := by
        refine p1wi_ae_of_local fun p hp => ?_
        have hp : A.s0 j < p.1 := hp
        obtain ⟨ρ, P⟩ := p1wi_par_sg hψ (hd p hp.le).1
        have h2 := hae w _ _ p P (by rw [(hd p hp.le).2.1]; exact hA.pol j p hp.le)
        filter_upwards [h2, mem_inf_of_left (continuous_fst.continuousAt.eventually
          (lt_mem_nhds hp))] with q hq hq'
        rwa [(hd q (le_of_lt hq')).2.1] at hq
      filter_upwards [p1wi_cyl_of h1] with q hq
      exact p1wi_formNeck_congr hq
  refine ⟨ξ, ⟨hanti, hreg, fun w z hz ψ hψ hzs hz0 => ?_⟩, fun x hx => p1wi_fx_nodal hx, hrep⟩
  obtain ⟨a, ha', hza⟩ := hz
  obtain ⟨j, hj⟩ := A.nodal_node a ha' _ hza
  obtain ⟨hψj, hzj, hzj0, hd⟩ := p1wi_neck_data hC hJ hj.symm
  refine p1wi_node_change hψj hψ hzj hzs hzj0 hz0 (huc w).continuousAt
    (hB.node w z ⟨a, ha', hza⟩ _ hψj hzj hzj0)
    ((p1wi_near_nodal hC w z).mono fun y hy => hanti w y hy) ?_
  refine (p1wi_neck_end hC hJ hB v hj.symm).congr (s₁ := A.s0 j + 1) fun p hp => ?_
  have hps : A.s0 j < p.1 := by linarith
  obtain ⟨h2, h3, -⟩ := hd p hps.le
  have hn : c w (p1wiSg (p1wiPs hC A j w) p) ∉ X.nodalPts := by rw [h3]; exact hA.pol j p hps.le
  have hc1 := (p1wi_neck_cls hC hJ hB hA v hj.symm hps).1
  have hc2 : ContinuousAt (p1wiRd (p1wiPs hC A j w) (u ∘ c w) fun y => ξ (c w y)) p := by
    refine ContinuousAt.clm_apply ?_ (p1wi_sg_smooth hψj h2).2.self_of_nhds.continuousAt
    exact ContinuousAt.comp (g := p1wiHF (u ∘ c w) fun y => ξ (c w y)) (hreg w _ hn).2
      (hψj.smooth_symm _ h2 |>.continuousAt.comp
        p1wi_contDiff_expPolar.continuous.continuousAt)
  have h4 : ∀ᶠ q in 𝓝 p ⊓ ae volume, p1wiRr hC v j w q =
      p1wiRd (p1wiPs hC A j w) (u ∘ c w) (fun y => ξ (c w y)) q := by
    filter_upwards [mem_inf_of_right (p1wi_neck_ae hC hJ hrep hj.symm),
      mem_inf_of_left (continuous_fst.continuousAt.eventually (lt_mem_nhds hps))] with q hq hq'
    exact (hq hq').symm
  exact tendsto_nhds_unique_of_eventuallyEq (hc1.tendsto.mono_left inf_le_left)
    (hc2.tendsto.mono_left inf_le_left) h4

include hC hJ in
/-- **Uniqueness of the form** with given block representatives. -/
theorem p1wi_on_unique (hA : P1WiAtl A) {v : (fibreBlocks A δ h0 hmono) 0}
    {ξ ξ' : Form E2 X} (hξ : P1WiOn c u (δ 0) ξ) (hξ' : P1WiOn c u (δ 0) ξ')
    (h : IsFormRep ξ v) (h' : IsFormRep ξ' v) (hn : ∀ x ∈ X.nodalPts, ξ x = 0)
    (hn' : ∀ x ∈ X.nodalPts, ξ' x = 0) : ξ = ξ' := by
  funext x
  obtain ⟨w, z, rfl⟩ := hC.surj x
  by_cases hz : c w z ∈ X.nodalPts
  · rw [hn _ hz, hn' _ hz]
  refine p1wiHat_inj (p := z) (q := u (c w z)) ?_
  have c1 := (hξ.reg w z hz).2
  have c2 := (hξ'.reg w z hz).2
  have key : ∀ (τ : ℝ × ℝ → S2) (ρ : S2 → ℝ × ℝ) (v₀ : ℝ × ℝ), P1WiPar τ ρ v₀ → τ v₀ = z →
      (∀ᶠ q in 𝓝 v₀ ⊓ ae volume, p1wiHF (u ∘ c w) (fun y => ξ (c w y)) (τ q) =
        p1wiHF (u ∘ c w) (fun y => ξ' (c w y)) (τ q)) →
      p1wiHF (u ∘ c w) (fun y => ξ (c w y)) z = p1wiHF (u ∘ c w) (fun y => ξ' (c w y)) z :=
    fun τ ρ v₀ P h1 h2 => p1wi_eq_of_ae c1 c2 P h1 h2
  rcases p1wi_cover hC A hz with ⟨i, z₀, p, hp, hz₀, rfl⟩ | ⟨j, z₀, p, hp, hz₀, hx⟩
  · refine key _ _ p (p1wi_par_disc z₀ (A.ε_pos i).ne' p) rfl ?_
    have h1 : ∀ᵐ q ∂cyl, ∀ e : Fin 2 × Fin (Module.finrank ℝ E2),
        formDiscRep A i e.1 e.2 ξ q = formDiscRep A i e.1 e.2 ξ' q := ae_all_iff.2 fun e =>
      (h.1 i e.1 e.2).symm.trans (h'.1 i e.1 e.2)
    filter_upwards [p1wi_of_cyl h1 (p := p) ⟨mem_univ _, (discD_sub hp).2⟩,
      mem_inf_of_left (isOpen_discD.mem_nhds hp)] with q hq hqD
    have hs : u (c w (p1wiDi z₀ (A.ε i) q)) ∈
        (extChartAt 𝓘(ℝ, E2) (u (c w z₀))).source := by
      have := hA.src i q (p1wi_disc_sub hqD)
      rwa [← hz₀, hC.disc] at this
    have h2 : formAt (X := sphere3) (u ∘ c w) z₀ (fun y => ξ (c w y)) (p1wiDi z₀ (A.ε i) q) =
        formAt (X := sphere3) (u ∘ c w) z₀ (fun y => ξ' (c w y)) (p1wiDi z₀ (A.ε i) q) := by
      refine ((p1wi_mat_crd _).symm.trans (congrArg p1wiMat (funext fun e => ?_))).trans
        (p1wi_mat_crd _)
      have h3 := hq e
      rw [formDiscRep, formDiscRep, ← hz₀, hC.disc, (hC.cmp w).formAt, (hC.cmp w).formAt] at h3
      exact mul_left_cancel₀ (discCut_pos hqD).ne' h3
    have e1 := p1wi_hat_formAt (u := u ∘ c w) (ξ := fun y => ξ (c w y))
      (p1wi_disc_src (z := z₀) (ε := A.ε i) q) hs
    have e2 := p1wi_hat_formAt (u := u ∘ c w) (ξ := fun y => ξ' (c w y))
      (p1wi_disc_src (z := z₀) (ε := A.ε i) q) hs
    exact e1.trans ((congrArg (fun L => ContinuousLinearMap.comp _
      (ContinuousLinearMap.comp L _)) h2).trans e2.symm)
  · obtain ⟨hψ, -, -, hd⟩ := p1wi_neck_data hC hJ hz₀
    obtain ⟨ρ, P⟩ := p1wi_par_sg hψ (hd p hp.le).1
    rw [← (hd p hp.le).2.1] at hx
    refine key _ ρ p P (hC.inj hx).2.symm ?_
    filter_upwards [mem_inf_of_left (continuous_fst.continuousAt.eventually (lt_mem_nhds hp)),
      mem_inf_of_right (p1wi_neck_ae hC hJ h hz₀), mem_inf_of_right (p1wi_neck_ae hC hJ h' hz₀)]
      with q hq h1 h2
    have hq : A.s0 j < q.1 := hq
    have hnq : c w (p1wiSg (p1wiPs hC A j w) q) ∉ X.nodalPts := by
      rw [(hd q hq.le).2.1]; exact hA.pol j q hq.le
    rw [p1wi_hat_of_rd' hψ (hd q hq.le).1 (hξ.anti w _ hnq),
      p1wi_hat_of_rd' hψ (hd q hq.le).1 (hξ'.anti w _ hnq), h1 hq, h2 hq]

end Main

end GWMemoir

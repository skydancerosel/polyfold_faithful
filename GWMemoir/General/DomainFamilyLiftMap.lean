import GWMemoir.General.DomainFamilyHolomorphic
import GWMemoir.General.GluedFamily

/-!
# Isomorphisms of glued surfaces given by lifts

HWZ, *Applications of Polyfold Theory I: The Polyfolds of Gromov–Witten Theory*, Memoirs AMS 248,
no. 1179, §2.1, Remark 2.10 and Theorem 2.19.

A map `Φ` between open subsets of the surfaces `S` and `S'` which respects the identifications defines a map
`S_c → S'_{c'}` of the glued surfaces.

## Main results

* `IsLiftMap`: the conditions on `Φ`; `IsLiftMap.map`, `IsLiftMap.map_proj`.
* **`IsLiftMap.exists_iso`**: if `Φ` is holomorphic, the map is an isomorphism of noded surfaces.
* **`coreSmoothAt_of_lifts`**, `coreContinuousAt_of_lifts`: the family is core-smooth if the lifts are smooth
  families.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false

open scoped Manifold ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace GWMemoir.General

open NodalSurface SmallDiskStructure

variable {m : ℕ} {X Y : NodalSurface m}

/-- **A map of glued surfaces given by lifts**: `Φ` is defined on the open set `A` of lifts, and `G ⊆ A` is a
set which contains a lift of every point. -/
structure IsLiftMap (𝒟 : SmallDiskStructure X) (𝒟' : SmallDiskStructure Y) (c : PlumbingPar X)
    (c' : PlumbingPar Y) (A G : Set X.S) (Φ : X.S → Y.S) : Prop where
  isOpen : IsOpen A
  sub : A ⊆ 𝒟.dom c
  good_sub : G ⊆ A
  cover : ∀ p ∈ 𝒟.dom c, ∃ q ∈ G, 𝒟.proj c q = 𝒟.proj c p
  maps : ∀ p ∈ A, Φ p ∈ 𝒟'.dom c'
  rel : ∀ p ∈ A, ∀ q ∈ A, 𝒟.proj c p = 𝒟.proj c q → 𝒟'.proj c' (Φ p) = 𝒟'.proj c' (Φ q)
  inj : ∀ p ∈ G, ∀ q ∈ G, 𝒟'.proj c' (Φ p) = 𝒟'.proj c' (Φ q) → 𝒟.proj c p = 𝒟.proj c q
  surj : ∀ ζ : 𝒟'.Glued c', ∃ p ∈ A, 𝒟'.proj c' (Φ p) = ζ

namespace IsLiftMap

variable {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c : PlumbingPar X}
  {c' : PlumbingPar Y} {A G : Set X.S} {Φ : X.S → Y.S} (h : IsLiftMap 𝒟 𝒟' c c' A G Φ)

include h in
lemma exists_good (ζ : 𝒟.Glued c) : ∃ p ∈ G, 𝒟.proj c p = ζ := by
  obtain ⟨p, hp, rfl⟩ := GluingRel.exists_rep (G := 𝒟.plumb c) ζ
  exact h.cover p hp

/-- The map of the glued surfaces. -/
def map (ζ : 𝒟.Glued c) : 𝒟'.Glued c' := 𝒟'.proj c' (Φ (h.exists_good ζ).choose)

lemma map_proj {p : X.S} (hp : p ∈ A) : h.map (𝒟.proj c p) = 𝒟'.proj c' (Φ p) :=
  h.rel _ (h.good_sub (h.exists_good _).choose_spec.1) p hp (h.exists_good _).choose_spec.2

lemma injective : Injective h.map := fun ζ ζ' he => by
  obtain ⟨p, hp, rfl⟩ := h.exists_good ζ
  obtain ⟨q, hq, rfl⟩ := h.exists_good ζ'
  rw [h.map_proj (h.good_sub hp), h.map_proj (h.good_sub hq)] at he
  exact h.inj p hp q hq he

lemma surjective : Surjective h.map := fun ζ => by
  obtain ⟨p, hp, rfl⟩ := h.surj ζ
  exact ⟨_, h.map_proj hp⟩

/-- Near the image of a lift in `A` the map is given by `Φ`. -/
lemma map_eventually {p : X.S} (hp : p ∈ A) :
    ∀ᶠ q in 𝓝 p, q ∈ A ∧ h.map (𝒟.proj c q) = 𝒟'.proj c' (Φ q) := by
  filter_upwards [h.isOpen.mem_nhds hp] with q hq using ⟨hq, h.map_proj hq⟩

lemma continuous (hΦ : ∀ p ∈ A, ContinuousAt Φ p) : Continuous h.map := by
  refine continuous_iff_continuousAt.2 fun ζ => ?_
  obtain ⟨p, hp, rfl⟩ := h.exists_good ζ
  have hA := h.good_sub hp
  refine (GluingRel.continuousAt_iff_comp_proj (G := 𝒟.plumb c) (h.sub hA)).2 ?_
  have h1 : ContinuousAt (fun q => 𝒟'.proj c' (Φ q)) p :=
    ContinuousAt.comp (g := 𝒟'.proj c') (GluingRel.continuousAt_proj (G := 𝒟'.plumb c') (h.maps p hA)) (hΦ p hA)
  exact h1.congr ((h.map_eventually hA).mono fun q hq => hq.2.symm)

/-- **The map is an isomorphism of noded surfaces.** -/
theorem exists_iso {k : AlmostComplexStructure E2 X.S} {k' : AlmostComplexStructure E2 Y.S}
    (hk : 𝒟.AgreesOn k) (hk' : 𝒟'.AgreesOn k')
    (hol : ∀ p ∈ A, ∃ T : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) Φ p T ∧ Injective T ∧
      ∀ v, T (k.J p v) = k'.J (Φ p) (T v))
    (hm : ∀ i, 𝒟'.proj c' (Φ (X.marked i)) = 𝒟'.proj c' (Y.marked i) ∧ X.marked i ∈ A)
    (hn : ∀ x : nodalPts X, c.at' x = 0 → x.1 ∈ A ∧ ∃ y : nodalPts Y, c'.at' y = 0 ∧
      𝒟'.proj c' (Φ x.1) = 𝒟'.proj c' y.1 ∧
        𝒟'.proj c' (Φ (partner x).1) = 𝒟'.proj c' (partner y).1)
    (hn' : ∀ y : nodalPts Y, c'.at' y = 0 → ∃ x : nodalPts X, c.at' x = 0 ∧
      𝒟'.proj c' (Φ x.1) = 𝒟'.proj c' y.1 ∧
        𝒟'.proj c' (Φ (partner x).1) = 𝒟'.proj c' (partner y).1) :
    ∃ φ : (𝒟.glueC c k hk).Iso (𝒟'.glueC c' k' hk'), ∀ ζ, φ.φ ζ = h.map ζ := by
  have hc : Continuous h.map := h.continuous fun p hp => (hol p hp).choose_spec.1.continuousAt
  let F : 𝒟.Glued c ≃ₜ 𝒟'.Glued c' :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective h.map ⟨h.injective, h.surjective⟩) hc
  have hF : ∀ ζ, F ζ = h.map ζ := fun _ => rfl
  -- the differential of the map at the image of a lift
  have key : ∀ p ∈ A, ∃ S : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h.map (𝒟.proj c p) S ∧
      Injective S ∧ ∀ v, S ((gluedJ hk).J (𝒟.proj c p) v) = (gluedJ hk').J (h.map (𝒟.proj c p)) (S v) := by
    intro p hp
    obtain ⟨T, hT, hTi, hTj⟩ := hol p hp
    have hpd := h.sub hp
    have hpd' := h.maps p hp
    have h1 : MDifferentiableAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GluingRel.loc (G := 𝒟.plumb c) hpd).symm (𝒟.proj c p) :=
      (GluingRel.contMDiffAt_loc_symm (G := 𝒟.plumb c) hpd).mdifferentiableAt (by simp)
    have h2 : (GluingRel.loc (G := 𝒟.plumb c) hpd).symm (𝒟.proj c p) = p := GluingRel.loc_symm_proj _
    have h3 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (𝒟'.proj c') (Φ p) ((𝒟'.plumb c').dproj (Φ p)) :=
      (GluingRel.mdifferentiableAt_proj (G := 𝒟'.plumb c') hpd').hasMFDerivAt
    have h4 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) (fun q => 𝒟'.proj c' (Φ q))
        ((GluingRel.loc (G := 𝒟.plumb c) hpd).symm (𝒟.proj c p)) (((𝒟'.plumb c').dproj (Φ p)).comp T) := by
      rw [h2]; exact HasMFDerivAt.comp p (g := 𝒟'.proj c') h3 hT
    have h5 := HasMFDerivAt.comp (𝒟.proj c p) (g := fun q => 𝒟'.proj c' (Φ q)) h4 h1.hasMFDerivAt
    set R : E2 →L[ℝ] E2 := mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) (GluingRel.loc (G := 𝒟.plumb c) hpd).symm (𝒟.proj c p)
      with hR
    have hRp : ∀ v, R ((𝒟.plumb c).dproj p v) = v := fun v => by
      exact GluingRel.dlocSymm_dproj (G := 𝒟.plumb c) hpd (GluingRel.mem_loc_source hpd) v
    have hRb : ∀ v, (𝒟.plumb c).dproj p (R v) = v := fun v => by
      obtain ⟨w, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hpd).2 v
      rw [hRp]
    have h6 : HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h.map (𝒟.proj c p)
        ((((𝒟'.plumb c').dproj (Φ p)).comp T).comp R) := by
      refine h5.congr_of_eventuallyEq ?_
      have h7 : Tendsto (GluingRel.loc (G := 𝒟.plumb c) hpd).symm (𝓝 (𝒟.proj c p)) (𝓝 p) := by
        have := h1.continuousAt.tendsto; rwa [h2] at this
      filter_upwards [h7.eventually (h.isOpen.mem_nhds hp),
        (GluingRel.loc (G := 𝒟.plumb c) hpd).open_target.mem_nhds (GluingRel.mem_loc_target hpd)] with ζ a1 a2
      have a3 := h.map_proj a1
      have a4 : 𝒟.proj c ((GluingRel.loc (G := 𝒟.plumb c) hpd).symm ζ) = ζ := GluingRel.proj_loc_symm hpd a2
      rw [a4] at a3
      exact a3
    refine ⟨_, h6, ?_, fun v => ?_⟩
    · have a1 := (GluingRel.mfderiv_proj_bijective (G := 𝒟'.plumb c') hpd').1
      intro v w hvw
      have a2 : R v = R w := hTi (a1 hvw)
      rw [← hRb v, a2, hRb]
    · obtain ⟨w, rfl⟩ := (GluingRel.mfderiv_proj_bijective (G := 𝒟.plumb c) hpd).2 v
      have a1 : (gluedJ hk).J (𝒟.proj c p) ((𝒟.plumb c).dproj p w) = (𝒟.plumb c).dproj p (k.J p w) :=
        (proj_holo hk hpd w).symm
      have a2 : (gluedJ hk').J (𝒟'.proj c' (Φ p)) ((𝒟'.plumb c').dproj (Φ p) (T w)) =
          (𝒟'.plumb c').dproj (Φ p) (k'.J (Φ p) (T w)) := (proj_holo hk' hpd' (T w)).symm
      have a3 : h.map (𝒟.proj c p) = 𝒟'.proj c' (Φ p) := h.map_proj hp
      change (𝒟'.plumb c').dproj (Φ p) (T (R ((gluedJ hk).J (𝒟.proj c p) ((𝒟.plumb c).dproj p w)))) =
        (gluedJ hk').J (h.map (𝒟.proj c p)) ((𝒟'.plumb c').dproj (Φ p) (T (R ((𝒟.plumb c).dproj p w))))
      rw [a1, hRp, hRp, a3, a2, hTj]
  have key' : ∀ ζ : 𝒟.Glued c, ∃ S : E2 →L[ℝ] E2, HasMFDerivAt 𝓘(ℝ, E2) 𝓘(ℝ, E2) h.map ζ S ∧
      Injective S ∧ ∀ v, S ((gluedJ hk).J ζ v) = (gluedJ hk').J (h.map ζ) (S v) := fun ζ => by
    obtain ⟨p, hp, rfl⟩ := h.exists_good ζ
    exact key p (h.good_sub hp)
  have hhol : ∀ ζ, HolMapAt (𝒟.glueC c k hk) (𝒟'.glueC c' k' hk') F ζ := fun ζ =>
    holMapAt_of_hasMFDerivAt (X := 𝒟.glueC c k hk) (X' := 𝒟'.glueC c' k' hk') hc.continuousAt
      (Eventually.of_forall fun ζ' => by
        obtain ⟨S, h1, -, h2⟩ := key' ζ'
        exact ⟨S, h1, h2⟩)
  have hinv := holMapAt_symm (X := 𝒟.glueC c k hk) (X' := 𝒟'.glueC c' k' hk') F hhol fun ζ => by
    obtain ⟨S, h1, h2, -⟩ := key' ζ
    have h3 : mfderiv 𝓘(ℝ, E2) 𝓘(ℝ, E2) F ζ = S := h1.mfderiv
    rw [h3]; exact h2
  refine ⟨isoOfHol F hhol hinv (fun i => ?_) ?_, fun _ => rfl⟩
  · change h.map (𝒟.proj c (X.marked i)) = 𝒟'.proj c' (Y.marked i)
    rw [h.map_proj (hm i).2, (hm i).1]
  · change Sym2.map h.map '' 𝒟.gluedNodes c = 𝒟'.gluedNodes c'
    have hA : ∀ x : nodalPts X, c.at' x = 0 → (partner x).1 ∈ A := fun x hx =>
      (hn (partner x) (by rwa [c.at_partner])).1
    ext e
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      obtain ⟨h1, y, h2, h3, h4⟩ := hn x hx
      refine ⟨y, h2, ?_⟩
      rw [Sym2.map_mk, h.map_proj h1, h.map_proj (hA x hx), h3, h4]
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨x, h2, h3, h4⟩ := hn' y hy
      refine ⟨_, ⟨x, h2, rfl⟩, ?_⟩
      rw [Sym2.map_mk, h.map_proj (hn x h2).1, h.map_proj (hA x h2), h3, h4]

end IsLiftMap

/-! ## 2. Families -/

section Families

variable {T W : Type} [TopologicalSpace T] [NormedAddCommGroup W] [NormedSpace ℝ W]
  {𝒟 : SmallDiskStructure X} {𝒟' : SmallDiskStructure Y} {c : T → PlumbingPar X} {c' : T → PlumbingPar Y}
  {f : ∀ t, 𝒟.Glued (c t) → 𝒟'.Glued (c' t)} {t₀ : T}

/-- **A family with smooth lifts is core-smooth**: it is enough to have a smooth lift near one of the lifts of
every point. -/
theorem coreSmoothAt_of_lifts {θ : T → W} (hθ : ContinuousAt θ t₀) (hc : SmoothPar θ c t₀)
    (h : ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X → ∃ p₁ ∈ 𝒟.dom (c t₀), 𝒟.proj (c t₀) p₁ = 𝒟.proj (c t₀) p₀ ∧
      ∃ F : W × X.S → Y.S, ContMDiffAt (𝓘(ℝ, W).prod 𝓘(ℝ, E2)) 𝓘(ℝ, E2) ∞ F (θ t₀, p₁) ∧
        F (θ t₀, p₁) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₁), z.2 ∈ 𝒟.dom (c z.1) →
          F (θ z.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
            𝒟'.proj (c' z.1) (F (θ z.1, z.2)) = f z.1 (𝒟.proj (c z.1) z.2)) :
    CoreSmoothAt 𝒟 𝒟' θ c c' f t₀ := by
  intro p₀ hp hn
  have hcc := hc.continuousAt hθ
  obtain ⟨p₁, h1, h2, F, hF, hFn, he⟩ := h p₀ hp hn
  rcases (proj_eq_iff hp h1).1 h2.symm with rfl | ⟨x, h3⟩
  · refine ⟨F, hF, hFn, ?_⟩
    have h4 : ContinuousAt (fun z : T × X.S => (c z.1, z.2)) (t₀, p₀) :=
      (ContinuousAt.comp (g := c) (f := Prod.fst) hcc continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [he, h4.eventually (eventually_mem_dom hp hn)] with z a1 a2 using a1 a2
  · obtain ⟨C, hC, hCe⟩ := hc
    have a1 := contMDiffAt_trans_family hC hCe.self_of_nhds h3
    have e0 : 𝒟.pt (partner x) (C (θ t₀) (nodeOf x) / 𝒟.chart x p₀) = p₁ := by
      have a2 := h3.eq_trans
      rw [SmallDiskStructure.trans, show (c t₀).at' x = C (θ t₀) (nodeOf x) by
        rw [← hCe.self_of_nhds]; rfl] at a2
      exact a2.symm
    refine ⟨fun z => F (z.1, 𝒟.pt (partner x) (C z.1 (nodeOf x) / 𝒟.chart x z.2)), ?_, ?_, ?_⟩
    · refine ContMDiffAt.comp (I' := 𝓘(ℝ, W).prod 𝓘(ℝ, E2)) (θ t₀, p₀) (g := F)
        (f := fun z : W × X.S => (z.1, 𝒟.pt (partner x) (C z.1 (nodeOf x) / 𝒟.chart x z.2))) ?_
        (contMDiffAt_fst.prodMk a1)
      dsimp only; rw [e0]; exact hF
    · dsimp only; rw [e0]; exact hFn
    · have b1 := eventually_relAt hcc h3
      have b2 : ContinuousAt (fun z : T × X.S => (z.1, 𝒟.trans (c z.1) x z.2)) (t₀, p₀) := by
        have b3 : ContinuousAt (fun z : T × X.S => (c z.1).at' x / 𝒟.chart x z.2) (t₀, p₀) := by
          refine ContinuousAt.div (ContinuousAt.comp (g := fun t => (c t).at' x) (f := Prod.fst)
            (continuousAt_at' hcc x) continuousAt_fst) ?_ h3.chart_ne_zero
          exact ContinuousAt.comp (g := 𝒟.chart x) (f := Prod.snd) ((𝒟.chart x).continuousAt h3.2.1.1)
            continuousAt_snd
        have b4 : ‖(c t₀).at' x / 𝒟.chart x p₀‖ ≤ 1 := by
          rw [norm_div]; exact div_le_one_of_le₀ h3.lt_norm.le (norm_nonneg _)
        exact continuousAt_fst.prodMk
          (ContinuousAt.comp (g := 𝒟.pt (partner x)) (contMDiffAt_pt b4).continuousAt b3)
      have e1 : 𝒟.trans (c t₀) x p₀ = p₁ := h3.eq_trans.symm
      have he' : ∀ᶠ z in 𝓝 (t₀, 𝒟.trans (c t₀) x p₀), z.2 ∈ 𝒟.dom (c z.1) →
          F (θ z.1, z.2) ∈ 𝒟'.dom (c' z.1) ∧
            𝒟'.proj (c' z.1) (F (θ z.1, z.2)) = f z.1 (𝒟.proj (c z.1) z.2) := by rw [e1]; exact he
      filter_upwards [b1, b2.eventually he', continuousAt_fst.eventually hCe] with z d1 d2 d3
      have d4 : 𝒟.trans (c z.1) x z.2 = 𝒟.pt (partner x) (C (θ z.1) (nodeOf x) / 𝒟.chart x z.2) := by
        rw [SmallDiskStructure.trans, ← d3]; rfl
      have d5 := d2 d1.symm.mem_dom
      rw [d4] at d5
      refine ⟨d5.1, d5.2.trans (congrArg (f z.1) ?_)⟩
      rw [← d4]; exact d1.proj_eq.symm

/-- **A family with continuous lifts is core-continuous.** -/
theorem coreContinuousAt_of_lifts (hcc : ContinuousAt c t₀)
    (h : ∀ p₀ ∈ 𝒟.dom (c t₀), p₀ ∉ nodalPts X → ∃ p₁ ∈ 𝒟.dom (c t₀), 𝒟.proj (c t₀) p₁ = 𝒟.proj (c t₀) p₀ ∧
      ∃ F : T × X.S → Y.S, ContinuousAt F (t₀, p₁) ∧
        F (t₀, p₁) ∉ nodalPts Y ∧ ∀ᶠ z in 𝓝 (t₀, p₁), z.2 ∈ 𝒟.dom (c z.1) →
          F z ∈ 𝒟'.dom (c' z.1) ∧ 𝒟'.proj (c' z.1) (F z) = f z.1 (𝒟.proj (c z.1) z.2)) :
    CoreContinuousAt 𝒟 𝒟' c c' f t₀ := by
  intro p₀ hp hn
  obtain ⟨p₁, h1, h2, F, hF, hFn, he⟩ := h p₀ hp hn
  rcases (proj_eq_iff hp h1).1 h2.symm with rfl | ⟨x, h3⟩
  · refine ⟨F, hF, hFn, ?_⟩
    have h4 : ContinuousAt (fun z : T × X.S => (c z.1, z.2)) (t₀, p₀) :=
      (ContinuousAt.comp (g := c) (f := Prod.fst) hcc continuousAt_fst).prodMk continuousAt_snd
    filter_upwards [he, h4.eventually (eventually_mem_dom hp hn)] with z a1 a2 using a1 a2
  · have b1 := eventually_relAt hcc h3
    have b2 : ContinuousAt (fun z : T × X.S => (z.1, 𝒟.trans (c z.1) x z.2)) (t₀, p₀) := by
      have b3 : ContinuousAt (fun z : T × X.S => (c z.1).at' x / 𝒟.chart x z.2) (t₀, p₀) := by
        refine ContinuousAt.div (ContinuousAt.comp (g := fun t => (c t).at' x) (f := Prod.fst)
          (continuousAt_at' hcc x) continuousAt_fst) ?_ h3.chart_ne_zero
        exact ContinuousAt.comp (g := 𝒟.chart x) (f := Prod.snd) ((𝒟.chart x).continuousAt h3.2.1.1)
          continuousAt_snd
      have b4 : ‖(c t₀).at' x / 𝒟.chart x p₀‖ ≤ 1 := by
        rw [norm_div]; exact div_le_one_of_le₀ h3.lt_norm.le (norm_nonneg _)
      exact continuousAt_fst.prodMk
        (ContinuousAt.comp (g := 𝒟.pt (partner x)) (contMDiffAt_pt b4).continuousAt b3)
    have e1 : 𝒟.trans (c t₀) x p₀ = p₁ := h3.eq_trans.symm
    refine ⟨fun z => F (z.1, 𝒟.trans (c z.1) x z.2), ?_, ?_, ?_⟩
    · exact ContinuousAt.comp (g := F) (f := fun z : T × X.S => (z.1, 𝒟.trans (c z.1) x z.2))
        (by dsimp only; rw [e1]; exact hF) b2
    · dsimp only; rw [e1]; exact hFn
    · have he' : ∀ᶠ z in 𝓝 (t₀, 𝒟.trans (c t₀) x p₀), z.2 ∈ 𝒟.dom (c z.1) →
          F z ∈ 𝒟'.dom (c' z.1) ∧ 𝒟'.proj (c' z.1) (F z) = f z.1 (𝒟.proj (c z.1) z.2) := by
        rw [e1]; exact he
      filter_upwards [b1, b2.eventually he'] with z d1 d2
      have d5 := d2 d1.symm.mem_dom
      exact ⟨d5.1, d5.2.trans (congrArg (f z.1) d1.proj_eq.symm)⟩

end Families

end GWMemoir.General
